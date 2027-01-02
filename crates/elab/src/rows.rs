//! Inferring rows: row comparisons put aside until more is known, and
//! defaulting row unknowns to the empty row (design C of
//! docs/proposals/effect-polymorphism.md, §5.C.1, D1123).
//!
//! The unifier decides `CompIn ?e B ≟ T` at once when `T` settles it
//! (`unify::row_rule`). When `T` is blocked (a definition stuck on an unknown
//! or a variable, which may yet compute to a `Comp`), `compare` accepts the
//! term and keeps the comparison here. Kept comparisons are retried in the
//! end-of-declaration rounds, with the auto arguments and instances
//! (`auto.rs`), after re-evaluating both sides. When the rounds stop making
//! progress, each row unknown that was made for a row-polymorphic function's
//! implicit row parameter and is still unsolved is set to the empty row, and
//! the comparisons are retried once more. `CompIn Empty B` is `B`, so
//! defaulting never makes a term ill typed; a comparison still failing then is
//! reported as a mismatch. Nothing unchecked reaches the kernel, which
//! re-checks the final term anyway.

use std::collections::BTreeSet;
use std::rc::Rc;

use crate::check::quote_or_written;
use stitchwort_core::budget::ResourceError;
use stitchwort_core::registry::Builtin;
use stitchwort_core::value::{Head, Spine, eval, force};
use stitchwort_core::{Ev, Icit, Name, Term, Value};
use stitchwort_syntax::Span;

use crate::Elaborator;
use crate::check::{Ctx, Result};
use crate::unify::{RowConstraint, unify_postponing};

/// A new unknown row, of type `Effect.Effects` where the prelude has it.
pub(crate) fn fresh_row(cx: &Ctx) -> Term {
    let meta = match cx.g().env.registry().data(Builtin::Row) {
        Some(row) => cx.fresh_meta_of(&Value::Data(row, Vec::new().into())),
        None => cx.fresh_meta(),
    };
    crate::check::note_param_origin(
        cx,
        &meta,
        &"row".into(),
        "the abilities of an effect row, not worked out".into(),
    );
    meta
}

/// A row unknown made for an implicit row parameter, with the context it was
/// made in.
#[derive(Clone)]
pub struct RowMeta {
    made_in: Rc<MadeIn>,
    meta: Term,
    span: Span,
    /// A divergence unknown (docs/proposals/partial-stage-3.md), defaulted
    /// to `Total` rather than to the empty row.
    divergence: bool,
    /// Set to the empty row before the end of the declaration
    /// ([`settling_empty`]), and so reported as defaulted.
    settled_empty: bool,
}

/// The context a row unknown was made in.
struct MadeIn {
    identity: u64,
    env: Vec<Value>,
    types: Vec<Value>,
    names: Vec<Name>,
}

impl MadeIn {
    /// `cx`, shared with the row unknown noted last if that was made in the
    /// same: one expression can make dozens, and their notes are kept until
    /// the declaration is done.
    fn of(cx: &Ctx) -> Rc<MadeIn> {
        let identity = cx.identity();
        if let Some(last) = cx.e.attempt.row_metas.borrow().last()
            && last.made_in.identity == identity
            // An identity says nothing of the names.
            && last.made_in.names == *cx.names
        {
            return last.made_in.clone();
        }
        Rc::new(MadeIn {
            identity,
            env: cx.env.clone(),
            types: cx.types.clone(),
            names: cx.names.clone(),
        })
    }

    fn context<'e>(&self, e: &'e Elaborator, span: Span) -> Ctx<'e> {
        Ctx::from_parts(
            e,
            self.env.clone(),
            self.types.clone(),
            self.names.clone(),
            span,
        )
    }
}

/// A row comparison put aside, with the context it was made in.
#[derive(Clone)]
pub struct Postponed {
    env: Vec<Value>,
    types: Vec<Value>,
    names: Vec<Name>,
    span: Span,
    constraint: RowConstraint,
}

impl Postponed {
    /// The context the comparison was made in, with the variables it was
    /// made under (inside function types) in scope, unnamed, so that its
    /// sides can be shown.
    fn context<'e>(&self, e: &'e Elaborator) -> Ctx<'e> {
        let mut cx = Ctx::from_parts(
            e,
            self.env.clone(),
            self.types.clone(),
            self.names.clone(),
            self.span,
        );
        while cx.level() < self.constraint.level {
            cx.bind_hidden("x".into(), Value::Sort(stitchwort_core::Sort::Type(0)));
        }
        cx
    }
}

/// Records `meta`, made for an implicit parameter of type `ty`, if `ty` is
/// `Effect.Effects`.
///
/// Says whether it is a row.
pub(crate) fn note_row_meta(cx: &Ctx, ty: &Value, meta: &Term) -> bool {
    let Some(Value::Data(d, _)) = crate::guess::force(&cx.g(), ty) else {
        return false;
    };
    let divergence = cx.g().env.registry().is_data(Builtin::Divergence, d);
    if !cx.g().env.registry().is_data(Builtin::Row, d) && !divergence {
        return false;
    }
    let made_in = MadeIn::of(cx);
    cx.e.attempt.row_metas.borrow_mut().push(RowMeta {
        made_in,
        meta: meta.clone(),
        span: cx.span,
        divergence,
        settled_empty: false,
    });
    !divergence
}

/// The unknown an implicit row parameter ends in now that it was given the
/// abilities of a computation run there: `?r` once `?e` is `{Emit Text | ?r}`.
///
/// Nothing may ever solve it. In `Open (() => prog ())`, for a proposition
/// `Open [e: Effects] (prog: () → {Fail | e} a)`, the call has no row of its
/// own to take `?e`'s from, and `?r` is the empty row: `e` is what the
/// program performs besides `Fail`. It is kept apart from the parameters
/// because it is defaulted later ([`Elaborator::default_rests`]).
#[derive(Clone)]
pub(crate) struct RowRest {
    row: RowMeta,
    /// Its number: an undo to before it was made takes this with it.
    pub(crate) unknown: usize,
    /// Whether it is also what a call's row ends in that nothing says: the
    /// `f` of `anyRow: Nat → {Fail | f} Nat`, run where `Emit Text` may be
    /// performed, can have it or not. Then it isn't defaulted.
    unsaid: bool,
}

/// What an unknown that a row ends in is.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum End {
    /// An implicit row parameter ([`note_row_meta`]) given nothing yet.
    Parameter,
    /// What a parameter ends in after the abilities it was given.
    Rest,
    /// One that a call's row nothing says ends in too ([`RowRest::unsaid`]).
    Unsaid,
    /// None of these: a lambda's own row, say.
    Other,
}

/// The unknown `item` stands for, if it still is one.
fn still_unknown(g: &Ev, item: &RowMeta) -> Result<Option<usize>> {
    Ok(match force(g, eval(g, &item.made_in.env, &item.meta)?)? {
        Value::Neutral(Head::Meta(m), _) => Some(m),
        _ => None,
    })
}

/// What `tail`, the end of a row, is.
pub(crate) fn end_of(cx: &Ctx, tail: &Value) -> Result<End> {
    let g = cx.g();
    let Value::Neutral(Head::Meta(unknown), _) = force(&g, tail.clone())? else {
        return Ok(End::Other);
    };
    let mut end = End::Other;
    for rest in cx.e.attempt.row_rests.borrow().iter() {
        if still_unknown(&g, &rest.row)? == Some(unknown) {
            if rest.unsaid {
                return Ok(End::Unsaid);
            }
            end = End::Rest;
        }
    }
    if end == End::Rest {
        return Ok(end);
    }
    for item in cx.e.attempt.row_metas.borrow().iter().rev() {
        if !item.divergence && still_unknown(&g, item)? == Some(unknown) {
            return Ok(End::Parameter);
        }
    }
    Ok(End::Other)
}

/// Notes that a computation is run in a row that ends in the unknown `tail`,
/// and performs only what that row names. If `tail` is a row parameter's, the
/// function given says it, as `() => fails 3` does for `{Fail | ?e}`: it is
/// no more unsaid than one given an ability.
pub(crate) fn note_given(cx: &Ctx, tail: &Value) -> Result<()> {
    if let tail @ Value::Neutral(Head::Meta(_), _) = force(&cx.g(), tail.clone())? {
        cx.e.attempt.rows_given.borrow_mut().push(tail);
    }
    Ok(())
}

/// Whether the unknown `tail` was given a function to run
/// ([`note_given`]).
pub(crate) fn was_given(cx: &Ctx, tail: &Value) -> Result<bool> {
    let g = cx.g();
    let Value::Neutral(Head::Meta(unknown), _) = force(&g, tail.clone())? else {
        return Ok(false);
    };
    for given in cx.e.attempt.rows_given.borrow().iter() {
        if matches!(force(&g, given.clone())?, Value::Neutral(Head::Meta(m), _) if m == unknown) {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Whether the row unknown `unknown` is an implicit row parameter's and no more:
/// not one that another ends in, nor one set to the empty row early.
pub(crate) fn only_a_parameter(e: &Elaborator, unknown: usize) -> bool {
    let of_it = |item: &RowMeta| matches!(item.meta.spine().0, Term::Meta(m) if *m == unknown);
    let rests = e.attempt.row_rests.borrow();
    let metas = e.attempt.row_metas.borrow();
    let mut metas = metas.iter().filter(|item| of_it(item));
    !rests.iter().any(|rest| rest.unknown == unknown)
        && metas.next().is_some_and(|item| !item.settled_empty)
        && metas.next().is_none()
}

/// Records `rest` ([`RowRest`]).
pub(crate) fn note_rest(cx: &Ctx, rest: &Term, unsaid: bool) {
    let Term::Meta(unknown) = rest.spine().0 else {
        return;
    };
    cx.e.attempt.row_rests.borrow_mut().push(RowRest {
        unknown: *unknown,
        row: RowMeta {
            made_in: MadeIn::of(cx),
            meta: rest.clone(),
            span: cx.span,
            divergence: false,
            settled_empty: false,
        },
        unsaid,
    });
}

/// Whether `v` mentions an unknown that nothing has solved, and each one it
/// mentions is one the end of the body settles, if nothing else does: a row
/// unknown (an ability row or a divergence) made in this attempt, or one
/// that a queued check with a default waits on (a number literal's type).
pub(crate) fn unsolved_until_the_end(cx: &Ctx, v: &Value) -> Result<bool> {
    let mut settled: stitchwort_core::collections::HashSet<usize> =
        cx.e.attempt
            .row_metas
            .borrow()
            .iter()
            .filter_map(|item| match item.meta.spine().0 {
                Term::Meta(m) => Some(*m),
                _ => None,
            })
            .collect();
    settled.extend(crate::queue::with_default(cx)?);
    let term = crate::interfaces::scanned(cx, v)?;
    let term = cx.e.zonk_keeping(&term, cx.level(), &|_| true)?;
    let mut any = false;
    for (t, _) in term.subterms() {
        if let Term::Meta(m) = t
            && *m != stitchwort_core::value::ELIDED
            && cx.g().meta_solution(*m).is_none()
        {
            if !settled.contains(m) {
                return Ok(false);
            }
            any = true;
        }
    }
    Ok(any)
}

/// The row unknown of `item`, as it now stands.
fn row_meta_value(e: &Elaborator, item: &RowMeta) -> Result<Value> {
    let cx = item.made_in.context(e, item.span);
    Ok(force(&cx.g(), cx.eval(&item.meta)?)?)
}

/// Runs `settle`, which sets row unknowns to the empty row before the end of
/// the declaration, and marks the row unknowns it set, so that an error found
/// later explains them as defaulted ones are.
pub(crate) fn settling_empty(cx: &Ctx, settle: impl FnOnce() -> Result<()>) -> Result<()> {
    let metas = cx.e.attempt.row_metas.borrow().clone();
    let mut unsolved = Vec::new();
    for (i, item) in metas.iter().enumerate() {
        if !item.divergence
            && matches!(
                row_meta_value(cx.e, item)?,
                Value::Neutral(Head::Meta(_), _)
            )
        {
            unsolved.push(i);
        }
    }
    settle()?;
    for i in unsolved {
        if is_empty_row(&cx.g(), &row_meta_value(cx.e, &metas[i])?)
            && let Some(item) = cx.e.attempt.row_metas.borrow_mut().get_mut(i)
        {
            item.settled_empty = true;
        }
    }
    Ok(())
}

/// The row unknowns not solved yet, for [`any_emptied`].
pub(crate) fn unsettled(cx: &Ctx) -> Result<Vec<RowMeta>> {
    let mut unsettled = Vec::new();
    for item in cx.e.attempt.row_metas.borrow().iter() {
        if !item.divergence
            && matches!(
                row_meta_value(cx.e, item)?,
                Value::Neutral(Head::Meta(_), _)
            )
        {
            unsettled.push(item.clone());
        }
    }
    Ok(unsettled)
}

/// Whether one of `rows`, unknown before ([`unsettled`]), is the empty row.
pub(crate) fn any_emptied(cx: &Ctx, rows: &[RowMeta]) -> Result<bool> {
    for item in rows {
        if is_empty_row(&cx.g(), &row_meta_value(cx.e, item)?) {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Whether `value`, forced, is the empty row.
fn is_empty_row(g: &Ev, value: &Value) -> bool {
    matches!(value, Value::Ctor(d, c, _) if Some((*d, *c)) == g.env.registry().ctor(Builtin::RowEmpty))
}

/// Why a row couldn't be built.
#[derive(Debug)]
pub(crate) enum RowFault {
    /// The prelude hasn't declared `Effects` yet.
    Missing,
    /// Computing the operation type took too long.
    Resource(ResourceError),
    /// The operations are `NoOp`: a row with no abilities, which must be
    /// `Empty`.
    NoAbilities,
}

/// The empty row, `Empty`. With [`ops_row`], the only place the elaborator
/// makes a value of type `Effects`, so the canonical-form invariant (a row
/// with no abilities is `Empty`, never `Ops NoOp NoRes`;
/// docs/proposals/effect-polymorphism.md §5.C.2) is checked in one place.
/// Rows are made by `effects::row_value` (the rows of `{A | e}` types),
/// `unify::row_rule` (a row unknown solved from a `Comp`) and
/// `default_rows` (an unsolved row unknown set to the empty row).
pub(crate) fn empty_row(g: &Ev) -> Option<Value> {
    let (data, ctor) = g.env.registry().ctor(Builtin::RowEmpty)?;
    Some(Value::Ctor(data, ctor, Vec::new().into()))
}

/// `Ops op res`, the row of a computation with at least one ability. `op`
/// is checked not to be `NoOp` (once computed): a debug assertion, and in
/// release builds a [`RowFault::NoAbilities`] the caller reports. The check
/// stays in release because a non-canonical row is silently wrong, not a
/// crash: `CompIn (Ops NoOp NoRes) a` is a tree where `CompIn Empty a` is
/// `a`, so the same pure function would compile two ways. It costs one
/// `force` of a term the caller just built.
pub(crate) fn ops_row(g: &Ev, op: Value, res: Value) -> std::result::Result<Value, RowFault> {
    let (Some((data, ctor)), Some(no_op)) = (
        g.env.registry().ctor(Builtin::RowOps),
        g.env.registry().data(Builtin::NoOp),
    ) else {
        return Err(RowFault::Missing);
    };
    let forced = force(g, op.clone()).map_err(RowFault::Resource)?;
    let none = matches!(forced, Value::Data(d, _) if d == no_op);
    debug_assert!(
        !none,
        "a row with no abilities must be `Empty`, not `Ops NoOp NoRes`"
    );
    if none {
        return Err(RowFault::NoAbilities);
    }
    Ok(Value::Ctor(data, ctor, vec![op, res].into()))
}

/// How many rows, each the tail of the one before, a row is written out with
/// as they are ([`flat_row`]).
const NESTED_AS_THEY_ARE: usize = 1;

/// `row`, written as one row where it ends in a row that ends in another, and
/// so on: `{State Nat | r}`, with `r` solved by `{Fail | s}` and `s` by `{Fail |
/// t}`. `None` for any other value, and for a row that ends in one other at
/// most, as in a handler inside one handler, which is left as it always was.
///
/// The value of `{A | r}` is `Ops (Plus A (rowOp r)) (PlusRes [A] [rowOp r] …
/// (rowRes r))`, which mentions `r` three times, so the term for a call under
/// `n` handlers whose rows end in each other had 3ⁿ parts (SW-7643). Written as
/// one row it has about n². The two are the same by computation, `rowOp (Ops op
/// res)` being `op`.
pub(crate) fn flat_row(g: &Ev, row: &Value) -> std::result::Result<Option<Value>, ResourceError> {
    let Some((data, ctor)) = g.env.registry().ctor(Builtin::RowOps) else {
        return Ok(None);
    };
    // Any other value is no row, and is left unforced.
    match row {
        Value::Ctor(d, c, _) if (*d, *c) == (data, ctor) => {}
        Value::Neutral(Head::Meta(_), _) => {}
        _ => return Ok(None),
    }
    Ok(flat_fields(g, row, NESTED_AS_THEY_ARE)?
        .map(|(op, res)| Value::Ctor(data, ctor, vec![op, res].into())))
}

/// `rowOp tail` and `rowRes tail`, for a row that ends in `tail`, where that row
/// is to be written as one ([`flat_row`]).
pub(crate) fn flat_tail(
    g: &Ev,
    tail: &Value,
) -> std::result::Result<Option<(Value, Value)>, ResourceError> {
    flat_fields(g, tail, NESTED_AS_THEY_ARE - 1)
}

/// A row that ends in an unknown not solved yet, `{A | ?e}`: the row with the
/// variable `level` in its place, and the unknown.
pub(crate) fn open_end(
    g: &Ev,
    level: usize,
    row: &Value,
) -> std::result::Result<Option<(Value, Value)>, ResourceError> {
    use stitchwort_core::value::Elim;
    let registry = g.env.registry();
    let (Some(ops), Some(plus), Some(plus_res), Some(row_op), Some(row_res)) = (
        registry.ctor(Builtin::RowOps),
        registry.data(Builtin::Plus),
        registry.def(Builtin::PlusRes),
        registry.def(Builtin::RowOp),
        registry.def(Builtin::RowRes),
    ) else {
        return Ok(None);
    };
    let (mut op, mut res) = match row {
        Value::Ctor(d, c, fields) if (*d, *c) == ops => match &fields[..] {
            [op, res] => (op.clone(), res.clone()),
            _ => return Ok(None),
        },
        _ => return Ok(None),
    };
    let mut labels = Vec::new();
    while let Value::Data(d, args) = &op
        && *d == plus
    {
        let (label, rest) = (args[0].clone(), args[1].clone());
        let (label_res, rest_res) = match &res {
            Value::Neutral(Head::Def(d), spine) if *d == plus_res => match &spine[..] {
                [_, _, Elim::App(label, _), Elim::App(rest, _)] => (label.clone(), rest.clone()),
                _ => return Ok(None),
            },
            _ => return Ok(None),
        };
        labels.push((label, label_res));
        (op, res) = (rest, rest_res);
    }
    let end = |v: &Value, of| match v {
        Value::Call(d, spine, _) | Value::Neutral(Head::Def(d), spine) if *d == of => {
            match &spine[..] {
                [Elim::App(end, _)] => Some(end.clone()),
                _ => None,
            }
        }
        _ => None,
    };
    let (Some(end), Some(end_res)) = (end(&op, row_op), end(&res, row_res)) else {
        return Ok(None);
    };
    let end = force(g, end)?;
    match (&end, force(g, end_res)?) {
        (Value::Neutral(Head::Meta(m), _), Value::Neutral(Head::Meta(n), _)) if *m == n => {}
        _ => return Ok(None),
    }
    let of = |def, v: Value| {
        stitchwort_core::value::apply(g, Value::Neutral(Head::Def(def), Spine::new()), v)
    };
    let var = Value::var_unmarked(level);
    let (op, res) = with_labels(
        plus,
        plus_res,
        labels,
        of(row_op, var.clone())?,
        of(row_res, var)?,
    );
    Ok(Some((Value::Ctor(ops.0, ops.1, vec![op, res].into()), end)))
}

/// `Plus A (Plus B … op)` and `PlusRes resA (PlusRes resB … res)`, for the
/// operations and results of `labels`.
fn with_labels(
    plus: stitchwort_core::DataId,
    plus_res: stitchwort_core::DefId,
    labels: Vec<(Value, Value)>,
    mut op: Value,
    mut res: Value,
) -> (Value, Value) {
    use stitchwort_core::Icit;
    use stitchwort_core::value::Elim;
    for (label, label_res) in labels.into_iter().rev() {
        let spine = vec![
            Elim::App(label.clone(), Icit::Implicit),
            Elim::App(op.clone(), Icit::Implicit),
            Elim::App(label_res, Icit::Explicit),
            Elim::App(res, Icit::Explicit),
        ];
        res = Value::Neutral(Head::Def(plus_res), spine.into_iter().collect::<Spine>());
        op = Value::Data(plus, vec![label, op].into());
    }
    (op, res)
}

/// The operations and results of `row` written as one, if more than `allowed`
/// rows in it are the tail of the one before.
fn flat_fields(
    g: &Ev,
    row: &Value,
    allowed: usize,
) -> std::result::Result<Option<(Value, Value)>, ResourceError> {
    use stitchwort_core::value::Elim;
    let registry = g.env.registry();
    let (Some(ops), Some(plus), Some(plus_res), Some(row_op), Some(row_res)) = (
        registry.ctor(Builtin::RowOps),
        registry.data(Builtin::Plus),
        registry.def(Builtin::PlusRes),
        registry.def(Builtin::RowOp),
        registry.def(Builtin::RowRes),
    ) else {
        return Ok(None);
    };
    let fields = |row: &Value| {
        Ok::<_, ResourceError>(match force(g, row.clone())? {
            Value::Ctor(d, c, fields) if (d, c) == ops => match &fields[..] {
                [op, res] => Some((op.clone(), res.clone())),
                _ => None,
            },
            _ => None,
        })
    };
    // `rowOp row` or `rowRes row`, for `row` an `Ops`: its field, and so on,
    // counted in `nested`. Nothing is forced, as that would take the step
    // uncounted, and write the end, `rowOp Empty`, another way.
    let through = |mut v: Value, of, second: bool, nested: &mut usize| {
        loop {
            let inner = match &v {
                Value::Call(d, spine, _) | Value::Neutral(Head::Def(d), spine) if *d == of => {
                    match &spine[..] {
                        [Elim::App(row, _)] => fields(row)?,
                        _ => None,
                    }
                }
                _ => None,
            };
            let Some((op, res)) = inner else {
                return Ok::<_, ResourceError>(v);
            };
            v = if second { res } else { op };
            *nested += 1;
        }
    };
    let Some((mut op, mut res)) = fields(row)? else {
        return Ok(None);
    };
    let (mut nested, mut nested_res) = (0, 0);
    let mut labels = Vec::new();
    loop {
        op = through(op, row_op, false, &mut nested)?;
        res = through(res, row_res, true, &mut nested_res)?;
        let (label, rest) = match &op {
            Value::Data(d, args) if *d == plus => match &args[..] {
                [label, rest] => (label.clone(), rest.clone()),
                _ => return Ok(None),
            },
            _ => break,
        };
        let (label_res, rest_res) = match &res {
            Value::Neutral(Head::Def(d), spine) if *d == plus_res => match &spine[..] {
                [_, _, Elim::App(label, _), Elim::App(rest, _)] => (label.clone(), rest.clone()),
                _ => return Ok(None),
            },
            _ => return Ok(None),
        };
        labels.push((label, label_res));
        (op, res) = (rest, rest_res);
    }
    if nested <= allowed || nested != nested_res {
        return Ok(None);
    }
    Ok(Some(with_labels(plus, plus_res, labels, op, res)))
}

/// [`empty_row`], for the elaborator: an error if the prelude lacks it.
pub(crate) fn empty_row_in(cx: &Ctx) -> Result<Value> {
    match empty_row(&cx.g()) {
        Some(value) => Ok(value),
        None => Err(missing(cx, Builtin::RowEmpty)),
    }
}

/// [`ops_row`], for the elaborator: a violation is an `E-INTERNAL` error.
pub(crate) fn ops_row_in(cx: &Ctx, op: Value, res: Value) -> Result<Value> {
    ops_row(&cx.g(), op, res).map_err(|fault| match fault {
        RowFault::Missing => missing(cx, Builtin::RowOps),
        RowFault::Resource(e) => e.into(),
        RowFault::NoAbilities => cx
            .error(
                "E-INTERNAL",
                "internal error: the elaborator made `Ops NoOp NoRes`, a row with no abilities",
                "here",
            )
            .with_note("a row with no abilities is `Empty`: a bug in the compiler"),
    })
}

fn missing(cx: &Ctx, b: Builtin) -> stitchwort_syntax::Diagnostic {
    match crate::check::builtin_ctor(cx, b) {
        Err(d) => d,
        Ok(_) => cx.error("E-INTERNAL", "internal error: no row constructor", "here"),
    }
}

/// After `found` failed to unify with `expected`: whether they unify once
/// the row comparisons that can't be decided yet are put aside. If so, those
/// are kept, to be retried later, and what unifying solved stays solved;
/// otherwise nothing changes.
pub(crate) fn postpone(cx: &mut Ctx, found: &Value, expected: &Value) -> Result<bool> {
    let snapshot = crate::undo::Snapshot::take(cx);
    match unify_postponing(&cx.u_typed(), cx.level(), found, expected)? {
        Some(put_aside) if !put_aside.is_empty() => {
            let mut kept = cx.e.attempt.row_constraints.borrow_mut();
            for constraint in put_aside {
                kept.push(Postponed {
                    env: cx.env.clone(),
                    types: cx.types.clone(),
                    names: cx.names.clone(),
                    span: cx.span,
                    constraint,
                });
            }
            Ok(true)
        }
        _ => {
            snapshot.restore(cx);
            Ok(false)
        }
    }
}

/// `value` read back and computed again, with `level` variables in scope: a
/// definition stuck on an unknown solved since takes its step.
pub(crate) fn refresh_at(cx: &Ctx, level: usize, value: &Value) -> Result<Value> {
    let env: Vec<Value> = (0..level).map(Value::var_unmarked).collect();
    Ok(eval(
        &cx.g(),
        &env,
        &quote_or_written(&cx.g(), level, value)?.0,
    )?)
}

/// What [`Elaborator::retry_one`] made of one comparison.
enum RetryOne {
    Waiting,
    Settled,
    Again(Vec<RowConstraint>),
}

impl Elaborator {
    /// Retries the row comparisons put aside. Whether any was settled. One
    /// that can't hold any more is an error.
    pub(crate) fn retry_rows(&self) -> Result<bool> {
        self.retry(0, false)
    }

    /// [`Elaborator::retry_rows`] for the comparisons put aside after the
    /// first `start`, which are left as they are (`check::pure_first`
    /// retries those its own expression put aside).
    pub(crate) fn retry_rows_from(&self, start: usize) -> Result<bool> {
        self.retry(start, false)
    }

    /// [`Elaborator::retry_rows_from`]. When `last` (after the row unknowns
    /// were defaulted, when nothing else will be learnt), a comparison whose
    /// row was settled as the empty one while its other side was stuck
    /// ([`SettledFirst::Waiting`]) is compared as it stands.
    fn retry(&self, start: usize, last: bool) -> Result<bool> {
        let kept = {
            let mut all = self.attempt.row_constraints.borrow_mut();
            let start = start.min(all.len());
            all.split_off(start)
        };
        let mut progress = false;
        let mut still = Vec::new();
        let mut rest = kept.into_iter();
        let mut outcome = Ok(());
        for item in rest.by_ref() {
            match self.retry_one(&item, last) {
                Ok(RetryOne::Waiting) => still.push(item),
                Ok(RetryOne::Settled) => progress = true,
                Ok(RetryOne::Again(again)) => {
                    for constraint in again {
                        still.push(Postponed {
                            constraint,
                            ..item.clone()
                        });
                    }
                }
                Err(e) => {
                    still.push(item);
                    outcome = Err(e);
                    break;
                }
            }
        }
        // Every exit puts back what it didn't settle, the unvisited rest
        // included: a caller that recovers from the error (`preadmit`)
        // would otherwise go on without those comparisons.
        {
            let mut all = self.attempt.row_constraints.borrow_mut();
            all.extend(still);
            all.extend(rest);
        }
        outcome.map(|()| progress)
    }

    /// One comparison of [`Elaborator::retry`], left in place.
    fn retry_one(&self, item: &Postponed, last: bool) -> Result<RetryOne> {
        let cx = item.context(self);
        let RowConstraint { level, a, b } = &item.constraint;
        let (fresh_a, fresh_b) = (refresh_at(&cx, *level, a)?, refresh_at(&cx, *level, b)?);
        match settled_first(&cx, (a, &fresh_a), (b, &fresh_b))? {
            SettledFirst::Waiting if !last => return Ok(RetryOne::Waiting),
            SettledFirst::No | SettledFirst::Waiting => {}
            SettledFirst::Abilities(comp) => return Err(settled_too_early(&cx, &comp)),
        }
        match unify_postponing(&cx.u(), *level, &fresh_a, &fresh_b)? {
            Some(again) if again.is_empty() => Ok(RetryOne::Settled),
            Some(again) => Ok(RetryOne::Again(again)),
            None => Err(explain_defaulted(
                cx.mismatch(&fresh_b, &fresh_a),
                &self.settled_early()?,
            )),
        }
    }

    /// At the end of a declaration, after the rounds: retries the row
    /// comparisons put aside until nothing changes, then defaults the
    /// remaining row unknowns to the empty row and retries once more, with
    /// the auto arguments and instances. A comparison still put aside then
    /// is reported.
    ///
    /// `stuck` is the error for the instances the rounds left waiting (kept
    /// as obligations): an instance whose type is stuck on a row unknown
    /// (`DecEq ({?e} List Nat)`) is found once the row is defaulted, so it's
    /// reported only if defaulting changes nothing. Instance resolution
    /// itself never guesses a row (SW-430).
    pub(crate) fn settle_rows(&self, stuck: Option<stitchwort_syntax::Diagnostic>) -> Result<()> {
        while self.retry_rows()? {}
        let mut defaulted = self.default_rows()?;
        let stuck = match defaulted.is_empty() {
            true => Ok(stuck),
            false => self.solve_obligations_to_the_end(),
        };
        let after = stuck.and_then(|stuck| {
            if let Some(d) = stuck {
                self.settle_rests(d)?;
            }
            while self.retry(0, true)? {}
            Ok(())
        });
        after.map_err(|d| explain_defaulted(d, &defaulted))?;
        if self.default_rests()? {
            self.solve_obligations()?;
            while self.retry(0, true)? {}
        }
        let first = self.attempt.row_constraints.borrow().first().cloned();
        if let Some(item) = first {
            let cx = item.context(self);
            let RowConstraint { a, b, .. } = &item.constraint;
            let d = cx
                .mismatch(b, a)
                .with_note("a row variable's row couldn't be worked out here");
            defaulted.extend(self.settled_early()?);
            return Err(explain_defaulted(d, &defaulted));
        }
        self.attempt.row_metas.borrow_mut().clear();
        self.attempt.row_rests.borrow_mut().clear();
        self.attempt.rows_given.borrow_mut().clear();
        Ok(())
    }

    /// Sets what a row parameter given abilities ends in to the empty row,
    /// as [`Self::default_rests`] does, where a local definition's body has
    /// it: whether any was. A local definition is lifted before the rest of
    /// the body is finished, and can't be with a row nothing says.
    ///
    /// With `early` the body around it failed, so only one that no code
    /// after the definition can say: it isn't in the definition's type, in
    /// what is in scope there, or in anything lifted beside it.
    pub(crate) fn default_local_rests(&self, early: bool) -> Result<bool> {
        if self.attempt.row_rests.borrow().is_empty() {
            return Ok(false);
        }
        let (mut inside, mut around) = (BTreeSet::new(), BTreeSet::new());
        let note = |t: &Term, level: usize, found: &mut BTreeSet<usize>| -> Result<()> {
            match self.zonk_keeping(t, level, &|_| true) {
                Ok(t) => {
                    crate::lift::metas(&t, found);
                    Ok(())
                }
                Err(d) if crate::undo::fatal(&d) => Err(d),
                Err(_) => Ok(()),
            }
        };
        {
            let drafts = self.attempt.drafts.borrow();
            let locals: Vec<Span> = (drafts.iter())
                .filter_map(|d| Some(d.local.as_ref()?.whole))
                .collect();
            if locals.is_empty() {
                return Ok(false);
            }
            for d in drafts.iter() {
                let n = d.env.len();
                let local = locals
                    .iter()
                    .any(|&whole| crate::lift::within(whole, d.span));
                note(&d.body, n, if local { &mut inside } else { &mut around })?;
                if early && d.local.is_some() {
                    note(&d.goal, n, &mut around)?;
                    for (l, ty) in d.types.iter().enumerate().take(n) {
                        let ty = crate::check::quote_folded(&self.ev(), l, ty)?;
                        note(&ty, l, &mut around)?;
                    }
                    for (l, def) in d.lets.iter().enumerate().take(n) {
                        if let Some(def) = def {
                            note(&def.value, l, &mut around)?;
                        }
                    }
                }
            }
        }
        let rests = self.attempt.row_rests.borrow().clone();
        let mut unsaid = Vec::new();
        for rest in rests.iter().filter(|rest| rest.unsaid) {
            unsaid.extend(still_unknown(&self.ev(), &rest.row)?);
        }
        let mut any = false;
        for rest in rests.into_iter().filter(|rest| !rest.unsaid) {
            if let Some(m) = still_unknown(&self.ev(), &rest.row)?
                && inside.contains(&m)
                && !unsaid.contains(&m)
                && !(early && around.contains(&m))
            {
                any |= self.default_row_of(rest.row)?;
            }
        }
        Ok(any)
    }

    /// Finds the instances that are left waiting, with `stuck` for an error,
    /// by [`Elaborator::default_rests`]. If that doesn't, `stuck` it is.
    fn settle_rests(&self, stuck: stitchwort_syntax::Diagnostic) -> Result<()> {
        if self.default_rests()? {
            let marks = crate::auto::Marks::of(self);
            match self.solve_obligations() {
                Err(d) if !crate::undo::fatal(&d) => {
                    marks.put_back(self);
                }
                settled => return settled,
            }
        }
        self.attempt.obligations.borrow_mut().clear();
        Err(stuck)
    }

    /// Sets what the row parameters given abilities end in ([`RowRest`]) to
    /// the empty row, where nothing solved it: whether any was. Last, after
    /// the defaults of [`Elaborator::default_rows`] and what they solve, so
    /// that it only decides a row that would be reported as unsolved.
    fn default_rests(&self) -> Result<bool> {
        let rests = std::mem::take(&mut *self.attempt.row_rests.borrow_mut());
        let (unsaid, rests): (Vec<_>, Vec<_>) = rests.into_iter().partition(|rest| rest.unsaid);
        let mut kept = Vec::new();
        for rest in &unsaid {
            kept.extend(still_unknown(&self.ev(), &rest.row)?);
        }
        let mut any = false;
        for rest in rests {
            match still_unknown(&self.ev(), &rest.row)? {
                Some(m) if !kept.contains(&m) => any |= self.default_row_of(rest.row)?,
                _ => {}
            }
        }
        // For another call, after what this one settled.
        self.attempt.row_rests.borrow_mut().extend(unsaid);
        Ok(any)
    }

    /// Where each row unknown set to the empty row by [`settling_empty`] was
    /// made, if it's still the empty row.
    fn settled_early(&self) -> Result<Vec<Span>> {
        let metas = self.attempt.row_metas.borrow().clone();
        let mut spans = Vec::new();
        for item in metas.iter().filter(|item| item.settled_empty) {
            if is_empty_row(&self.ev(), &row_meta_value(self, item)?) {
                spans.push(item.span);
            }
        }
        Ok(spans)
    }

    /// Sets each row unknown made for an implicit row parameter, and still
    /// unsolved, to the empty row. Where each one that was set was made (the
    /// calls whose row became empty).
    fn default_rows(&self) -> Result<Vec<Span>> {
        let metas = std::mem::take(&mut *self.attempt.row_metas.borrow_mut());
        let mut defaulted = Vec::new();
        for item in metas {
            let (span, divergence) = (item.span, item.divergence);
            if self.default_row_of(item)? && !divergence {
                defaulted.push(span);
            }
        }
        Ok(defaulted)
    }

    /// Sets the unknown `item` was made for, if still unsolved, to the empty
    /// row, or a divergence to `Total`: whether it did.
    fn default_row_of(&self, item: RowMeta) -> Result<bool> {
        let cx = item.made_in.context(self, item.span);
        let value = cx.eval(&item.meta)?;
        if !matches!(
            force(&cx.g(), value.clone())?,
            Value::Neutral(Head::Meta(_), _)
        ) {
            return Ok(false);
        }
        // An unknown divergence that nothing settled is `Total`: the
        // callbacks were total.
        if item.divergence {
            let total = crate::effects::div_ctor(&cx, Builtin::DivTotal)?;
            cx.unify_settling(&value, &total)?;
            return Ok(true);
        }
        let empty = empty_row_in(&cx)?;
        cx.unify(&value, &empty)
    }
}

/// Gives unknown `m` its default now, if it is an unsolved row or divergence
/// that the end of the declaration would give one: whether it did.
pub(crate) fn default_row(cx: &Ctx, m: usize) -> Result<bool> {
    let metas = &cx.e.attempt.row_metas;
    let mut found = None;
    for (i, item) in metas.borrow().iter().enumerate() {
        if let Term::Meta(n) = item.meta.spine().0
            && matches!(
                force(&cx.g(), crate::queue::on(*n))?,
                Value::Neutral(Head::Meta(n), _) if n == m
            )
        {
            found = Some((i, item.clone()));
            break;
        }
    }
    let Some((i, item)) = found else {
        return Ok(false);
    };
    let settled = cx.e.default_row_of(item)?;
    if settled && let Some(item) = metas.borrow_mut().get_mut(i) {
        item.settled_empty = true;
    }
    Ok(settled)
}

/// An implicit row parameter of a call in a declaration's own type that nothing
/// said the abilities of, and so the empty row, as
/// [`explain_header_row`] needs it.
#[derive(Clone)]
pub(crate) struct HeaderRow {
    /// The call.
    span: Span,
    callee: stitchwort_core::DefId,
    param: Rc<str>,
}

/// The unknowns of implicit row parameters not solved yet: asked before the
/// header is finished, for [`header_rows`].
pub(crate) fn waiting_rows(e: &Elaborator) -> Result<Vec<(usize, Span)>> {
    let mut waiting = Vec::new();
    for item in e.attempt.row_metas.borrow().iter() {
        if !item.divergence
            && let Term::Meta(m) = item.meta.spine().0
            && still_unknown(&e.ev(), item)?.is_some()
        {
            waiting.push((*m, item.span));
        }
    }
    Ok(waiting)
}

/// Those of `waiting` that the end of the header made the empty row.
pub(crate) fn header_rows(e: &Elaborator, waiting: Vec<(usize, Span)>) -> Vec<HeaderRow> {
    let metas = e.attempt.store.metas.borrow();
    (waiting.into_iter())
        .filter_map(|(m, span)| {
            let meta = metas.get(m)?;
            Some(HeaderRow {
                span,
                callee: meta.callee?,
                param: meta.param.clone()?,
            })
        })
        .collect()
}

/// Says of a mismatch between `a` and `b`, alike but for arguments the compiler
/// fills in, that one of them is a row of the declaration's own type that was
/// taken as empty, where that is so: at the call there, with what else was
/// worked out from it (SW-5628). The call may mean it so, `List.map` over a
/// function whose results are computations left unrun, so nothing is said until
/// a mismatch shows that it didn't.
pub(crate) fn explain_header_row(
    cx: &Ctx,
    d: stitchwort_syntax::Diagnostic,
    a: &Value,
    b: &Value,
) -> stitchwort_syntax::Diagnostic {
    let rows = cx.e.decl.header_rows.borrow();
    if rows.is_empty() {
        return d;
    }
    let (g, level) = (cx.g(), cx.level());
    let quote = |v: &Value| stitchwort_core::value::quote_shown_within_words(&g, level, v);
    let (Some(a), Some(b)) = (quote(a), quote(b)) else {
        return d;
    };
    let empty = |t: &Term| {
        let ctor = g.env.registry().ctor(Builtin::RowEmpty);
        matches!(t.strip_loc(), Term::Ctor(d, c, _) if Some((*d, *c)) == ctor)
    };
    let comp = g.env.registry().data(Builtin::Comp);
    let computation = |t: &Term| matches!(t.strip_loc(), Term::Data(d, _) if Some(*d) == comp);
    for row in rows.iter() {
        let params = implicit_params(g.def(row.callee).ty());
        let Some(at) = params.iter().position(|p| **p == *row.param) else {
            continue;
        };
        // The implicit arguments of each call of it, with the row empty or not.
        let calls = |side: &Term, wanted: bool| -> Option<Vec<Term>> {
            side.subterms().find_map(|(part, _)| {
                let (head, args) = part.spine_icit();
                if !matches!(head.strip_loc(), Term::Def(f) if *f == row.callee) {
                    return None;
                }
                let implicit: Vec<Term> = (args.iter())
                    .filter(|(_, icit)| *icit != Icit::Explicit)
                    .map(|(arg, _)| (*arg).clone())
                    .collect();
                (empty(implicit.get(at)?) == wanted).then_some(implicit)
            })
        };
        let (stated, other) = match (calls(&a, true), calls(&b, false)) {
            (Some(stated), Some(other)) => (stated, other),
            _ => match (calls(&b, true), calls(&a, false)) {
                (Some(stated), Some(other)) => (stated, other),
                _ => continue,
            },
        };
        let callee = g.def(row.callee).name();
        let left = (params.iter().zip(stated.iter().zip(&other)))
            .find(|(_, (stated, other))| computation(stated) && !computation(other))
            .map(|(param, (stated, _))| {
                format!(", and its `{param}` as `{}`", cx.show_term(stated))
            })
            .unwrap_or_default();
        return d
            .with_label(
                row.span,
                format!("`{callee}`'s implicit `{}` is the empty row here", row.param),
            )
            .with_note(format!(
                "nothing in the declaration's type says which abilities this `{callee}` performs, so \
                 its `{0}` was taken as the empty row{left}. If it was meant to perform some, write \
                 them in the type of the function it is given, `{{Fail}} T` or `{{{0}}} T` for a \
                 `[{0}: Effect.Effects]` of the declaration, or give that row with `[{0} := {0}]`",
                row.param
            ));
    }
    d
}

/// The names of the implicit parameters of a function of type `ty`, in order.
fn implicit_params(ty: &Term) -> Vec<Name> {
    let mut names = Vec::new();
    let mut ty = ty.strip_loc();
    while let Term::Pi(name, icit, _, rest, _) = ty {
        if *icit != Icit::Explicit {
            names.push(name.clone());
        }
        ty = rest.strip_loc();
    }
    names
}

/// The row and divergence unknowns not solved yet, which the end of a part,
/// or of a local definition, sets if nothing else does
/// ([`Elaborator::settle_rows`]).
pub(crate) fn unsolved_rows(cx: &Ctx) -> Result<Vec<usize>> {
    let mut unsolved = Vec::new();
    for item in cx.e.attempt.row_metas.borrow().iter() {
        if let Term::Meta(m) = item.meta.spine().0
            && let Value::Neutral(Head::Meta(m), _) = force(&cx.g(), crate::queue::on(*m))?
        {
            unsolved.push(m);
        }
    }
    Ok(unsolved)
}

/// What [`settled_first`] found.
enum SettledFirst {
    /// The comparison's row is still unknown, or isn't the empty row: it's
    /// retried as usual.
    No,
    /// The row was settled as the empty one while the other side is still
    /// stuck on an unknown: kept as it is until that's known.
    Waiting,
    /// The row was settled as the empty one, and the other side is a `Comp`
    /// over at least one ability: this type.
    Abilities(Value),
}

/// For a comparison `CompIn ?e B ≟ T` put aside while `T` was blocked,
/// whether `?e` was meanwhile settled as the empty row (by
/// `effects::settle_empty`, by the apartness rule in another comparison, or
/// by defaulting) before `T` was known. `CompIn Empty B` is `B`, so retrying
/// it as it now stands would compare `B` with `T` and lose what it was for:
/// if `T` becomes a `Comp` over abilities, D1124 makes the callback
/// effectful, and going on would pass the computation as data (SW-437). So
/// while `T` is stuck on an unknown it waits, and once it's such a `Comp` it's
/// an error. Each side is given as put aside and as computed again. The
/// same goes for `CompD ?d ?e B` (a bare row that may be partial,
/// docs/proposals/partial-stage-3.md §2.2) once `?d` is `Total`.
fn settled_first(cx: &Ctx, a: (&Value, &Value), b: (&Value, &Value)) -> Result<SettledFirst> {
    let g = cx.g();
    let (Some(comp_in), Some(comp), Some(plus), Some(empty)) = (
        g.env.registry().def(Builtin::CompIn),
        g.env.registry().data(Builtin::Comp),
        g.env.registry().data(Builtin::Plus),
        g.env.registry().ctor(Builtin::RowEmpty),
    ) else {
        return Ok(SettledFirst::No);
    };
    let comp_d = g.env.registry().def(Builtin::CompD);
    let total = g.env.registry().ctor(Builtin::DivTotal);
    for ((side, _), (_, other)) in [(a, b), (b, a)] {
        let Value::Neutral(Head::Def(d), spine) = side else {
            continue;
        };
        let row = if *d == comp_in && spine.len() == 2 {
            spine.first()
        } else if Some(*d) == comp_d && spine.len() == 3 {
            let Some(stitchwort_core::value::Elim::App(div, _)) = spine.first() else {
                continue;
            };
            if !matches!(force(&g, div.clone())?, Value::Ctor(d, c, _) if Some((d, c)) == total) {
                continue;
            }
            spine.get(1)
        } else {
            continue;
        };
        let Some(stitchwort_core::value::Elim::App(row, _)) = row else {
            continue;
        };
        if !matches!(force(&g, row.clone())?, Value::Ctor(d, c, _) if (d, c) == empty) {
            continue;
        }
        let other = force(&g, other.clone())?;
        let decided = match &other {
            Value::Data(d, args) if *d == comp && args.len() == 3 => {
                match force(&g, args[0].clone())? {
                    Value::Data(p, _) if p == plus => {
                        return Ok(SettledFirst::Abilities(other));
                    }
                    Value::Data(..) => true,
                    _ => false,
                }
            }
            _ => crate::unify::rigid_head(&g, &other).is_some(),
        };
        if !decided && crate::interfaces::has_unsolved(cx, &other)? {
            return Ok(SettledFirst::Waiting);
        }
        return Ok(SettledFirst::No);
    }
    Ok(SettledFirst::No)
}

/// The error for [`SettledFirst::Abilities`]: `comp` is the callback's
/// result type.
fn settled_too_early(cx: &Ctx, comp: &Value) -> stitchwort_syntax::Diagnostic {
    let shown = cx.show(comp);
    cx.error(
        "E-ABILITY",
        format!(
            "a callback here returns `{shown}`, which performs abilities where none are allowed"
        ),
        "this call's row was settled as the empty row (pure) before the callback's type was known",
    )
    .with_kind(stitchwort_syntax::Kind::Ability)
    .with_note(
        "a callback that performs abilities makes the call perform them too (D1124), which \
         isn't allowed where a pure value is expected; handle the abilities, or make the \
         callback's type known earlier",
    )
}

/// Adds to `d`, an error found after the row unknowns at `defaulted` were set
/// to the empty row, where that happened and why (as
/// `numbers::explain_default` does for a literal made `Nat`).
fn explain_defaulted(
    d: stitchwort_syntax::Diagnostic,
    defaulted: &[Span],
) -> stitchwort_syntax::Diagnostic {
    const NOTE: &str = "nothing said which abilities this call may perform, so its row defaulted \
                        to the empty row (pure); give the callback's type, or annotate the \
                        result, if it was meant to perform something";
    let Some(first) = defaulted.first() else {
        return d;
    };
    // An error explained once already (when it was found) isn't again.
    if d.notes.iter().any(|note| note == NOTE) {
        return d;
    }
    d.with_label(*first, "the row of this call was set to the empty row")
        .with_note(NOTE)
}

/// The note for unknown `m`, unsolved, when it is an implicit parameter of a
/// handler (`db` of `Sql.overPostgres`) that its parameters' types write only
/// in the ability it handles (`Sql db`): nothing but a program that performs
/// the ability can fix it, or what the result is used for, where its type has
/// it too (`r` of `Sql.outcome`). `None` for any other unknown, and where
/// another unknown was made equal to it, as one that a performed operation
/// left is.
pub(crate) fn never_performed_note(e: &Elaborator, m: usize) -> Option<String> {
    let (callee, param) = {
        let metas = e.attempt.store.metas.borrow();
        let meta = metas.get(m)?;
        let linked = metas
            .iter()
            .any(|o| matches!(&o.solution, Some(Value::Neutral(Head::Meta(n), _)) if *n == m));
        if linked {
            return None;
        }
        (meta.callee?, meta.param.clone()?)
    };
    let def = e.kernel.def(callee);
    let (ability, in_result) = handled_with(e, def.ty(), &param)?;
    let callee = def.name();
    if in_result {
        return Some(format!(
            "`{callee}`'s implicit `{param}` comes from `{ability} {param}`, which the program \
             given may perform and never does, so nothing says what `{param}` is. Give it with \
             `[{param} := T]`, where `T` is the type expected where this is used"
        ));
    }
    Some(format!(
        "`{callee}`'s implicit `{param}` is only in `{ability} {param}`, the ability it handles, and \
         the program given never performs `{ability}`, so nothing says what `{param}` is. Write the \
         program's type, as in `(…: () → {{{ability} T}} …)` with your own `T`, or give it with \
         `[{param} := T]`"
    ))
}

/// The ability in whose arguments alone the parameters of `ty` mention its
/// implicit parameter `param`, if there is one, and whether the result type
/// mentions it too (what `ty` ends in is what its caller sees, so where it
/// doesn't the ability is handled).
fn handled_with(e: &Elaborator, ty: &Term, param: &str) -> Option<(String, bool)> {
    let mut rest = ty;
    loop {
        let Term::Pi(x, icit, _, cod, _) = rest.strip_loc() else {
            return None;
        };
        rest = cod;
        if **x == *param && *icit == stitchwort_core::Icit::Implicit {
            break;
        }
    }
    let mut ability = None;
    let mut ix = 0;
    while let Term::Pi(_, _, dom, cod, _) = rest.strip_loc() {
        let mut pending = vec![(&**dom, ix)];
        while let Some((term, ix)) = pending.pop() {
            let label = match term {
                Term::Data(d, _) => e.tables.abilities.iter().find(|a| a.op_data == *d),
                Term::App(..) => match term.spine().0 {
                    Term::Def(id) => e.tables.abilities.iter().find(|a| a.res == *id),
                    _ => None,
                },
                _ => None,
            };
            match (label, term) {
                (Some(label), _) if term.mentions(ix) => {
                    if ability.as_ref().is_some_and(|a| *a != label.name) {
                        return None;
                    }
                    ability = Some(label.name.clone());
                }
                (Some(_), _) => {}
                (None, Term::Var(i) | Term::Case(i, ..) | Term::NumCase(i, ..)) if *i == ix => {
                    return None;
                }
                _ => term.for_each_child(|child, under| pending.push((child, ix + under))),
            }
        }
        ix += 1;
        rest = cod;
    }
    ability.map(|ability| (ability, rest.mentions(ix)))
}

/// `unify::row_rule`, one test per row of its table, against the unifier
/// directly (docs/proposals/effect-polymorphism.md §5.C.1).
#[cfg(test)]
mod tests {
    use std::rc::Rc;

    use stitchwort_core::partial::Primitive;
    use stitchwort_core::value::{Elim, Head};
    use stitchwort_core::{Icit, Sort};
    use stitchwort_syntax::SourceMap;

    use super::*;
    use crate::unify::unify;
    use stitchwort_core::ProofMark;

    /// Runs `test` with the core loaded, on a thread with room for it.
    fn with_core(test: impl FnOnce(&Elaborator) + Send + 'static) {
        std::thread::Builder::new()
            .stack_size(256 << 20)
            .spawn(move || {
                let mut sources = SourceMap::new();
                let file = sources.add("<prelude>", crate::prelude());
                let module = stitchwort_syntax::parse_module(file, crate::prelude())
                    .expect("the core parses");
                let mut e = Elaborator::new();
                e.unit.loading_prelude = true;
                let diagnostics = e.elaborate_module(&module);
                assert!(
                    diagnostics
                        .iter()
                        .all(|d| d.severity != stitchwort_syntax::Severity::Error),
                    "the core checks"
                );
                e.finish_core(crate::prelude()).expect("a complete core");
                test(&e);
            })
            .expect("a thread")
            .join()
            .expect("the test passes");
    }

    fn span() -> Span {
        let mut sources = SourceMap::new();
        Span::point(sources.add("test", ""), 0)
    }

    fn data(g: &crate::unify::Unifier<'_>, builtin: Builtin, args: Vec<Value>) -> Value {
        Value::Data(
            g.env.registry().data(builtin).expect("a built-in"),
            args.into(),
        )
    }

    fn applied(head: Head, args: Vec<Value>) -> Value {
        Value::Neutral(
            head,
            args.into_iter()
                .map(|a| Elim::App(a, Icit::Explicit))
                .collect(),
        )
    }

    fn nat(g: &crate::unify::Unifier<'_>) -> Value {
        data(g, Builtin::Nat, Vec::new())
    }

    /// A fresh row unknown `?e`, and `CompIn ?e result`.
    fn comp_in(g: &crate::unify::Unifier<'_>, result: Value) -> (usize, Value) {
        let meta = g.store.new_meta(span());
        let comp_in = g.env.registry().def(Builtin::CompIn).expect("CompIn");
        let row = applied(Head::Meta(meta), Vec::new());
        (meta, applied(Head::Def(comp_in), vec![row, result]))
    }

    /// Whether `?meta` was solved with the row constructor `which`.
    fn solved_with(g: &crate::unify::Unifier<'_>, meta: usize, which: Builtin) -> bool {
        let (d, c) = g.env.registry().ctor(which).expect("a constructor");
        matches!(
            g.meta_solution(meta).map(|v| force(g, v)),
            Some(Ok(Value::Ctor(d2, c2, _))) if d2 == d && c2 == c
        )
    }

    #[test]
    fn a_data_type_makes_the_row_empty_and_the_results_are_compared() {
        with_core(|e| {
            let g = &e.unifier();
            let (meta, left) = comp_in(g, nat(g));
            assert!(unify(g, 0, &left, &nat(g)).unwrap());
            assert!(solved_with(g, meta, Builtin::RowEmpty));
            let (_, left) = comp_in(g, nat(g));
            let boolean = data(g, Builtin::Bool, Vec::new());
            assert!(!unify(g, 0, &left, &boolean).unwrap());
        });
    }

    #[test]
    fn a_function_type_a_sort_and_a_variable_make_the_row_empty() {
        with_core(|e| {
            let g = &e.unifier();
            let nat_id = g.env.registry().data(Builtin::Nat).expect("Nat");
            let nat_term = Rc::new(Term::Data(nat_id, Vec::new()));
            let function = eval(
                g,
                &[],
                &Term::Pi(
                    "x".into(),
                    Icit::Explicit,
                    nat_term.clone(),
                    nat_term,
                    ProofMark::Unknown,
                ),
            )
            .unwrap();
            for (level, other) in [
                (0, function),
                (0, Value::Sort(Sort::Type(0))),
                (1, Value::var_unmarked(0)),
            ] {
                let (meta, left) = comp_in(g, other.clone());
                assert!(unify(g, level, &left, &other).unwrap());
                assert!(solved_with(g, meta, Builtin::RowEmpty));
            }
        });
    }

    #[test]
    fn a_comp_over_abilities_gives_its_row() {
        with_core(|e| {
            let g = &e.unifier();
            let no_op = data(g, Builtin::NoOp, Vec::new());
            let ops = data(g, Builtin::Plus, vec![nat(g), no_op]);
            // Closed, so that it can be part of `?e`'s solution.
            let res = eval(
                g,
                &[],
                &Term::Lam(
                    "o".into(),
                    Icit::Explicit,
                    Rc::new(Term::Sort(Sort::Type(0))),
                    ProofMark::Unknown,
                ),
            )
            .unwrap();
            let comp = data(g, Builtin::Comp, vec![ops, res, nat(g)]);
            let (meta, left) = comp_in(g, nat(g));
            assert!(unify(g, 0, &left, &comp).unwrap());
            assert!(solved_with(g, meta, Builtin::RowOps));
        });
    }

    /// A row that ends in a row that ends in another is written as one: the same
    /// row, whose size doesn't triple with each. One that ends in one other
    /// stays as it is, and so does the empty row at the end (SW-7643).
    #[test]
    fn rows_that_end_in_each_other_are_written_as_one() {
        with_core(|e| {
            let g = &e.unifier();
            let registry = g.env.registry();
            let nat = Rc::new(Term::Data(registry.data(Builtin::Nat).unwrap(), Vec::new()));
            let def = |b| Term::Def(registry.def(b).unwrap());
            let row = |nested: usize| {
                let (data, empty) = registry.ctor(Builtin::RowEmpty).unwrap();
                let (_, ops) = registry.ctor(Builtin::RowOps).unwrap();
                let plus = registry.data(Builtin::Plus).unwrap();
                let mut row = Term::Ctor(data, empty, Vec::new());
                for _ in 0..=nested {
                    let rest = Term::app_icit(def(Builtin::RowOp), row.clone(), Icit::Explicit);
                    let op = Term::Data(plus, vec![nat.clone(), Rc::new(rest.clone())]);
                    let res_nat =
                        Term::Lam("o".into(), Icit::Explicit, nat.clone(), ProofMark::Unknown);
                    let mut res =
                        Term::app_icit(def(Builtin::PlusRes), nat.as_ref().clone(), Icit::Implicit);
                    res = Term::app_icit(res, rest, Icit::Implicit);
                    res = Term::app_icit(res, res_nat, Icit::Explicit);
                    let rest_res = Term::app_icit(def(Builtin::RowRes), row, Icit::Explicit);
                    res = Term::app_icit(res, rest_res, Icit::Explicit);
                    row = Term::Ctor(data, ops, vec![Rc::new(op), Rc::new(res)]);
                }
                eval(g, &[], &row).unwrap()
            };
            g.machine.glue.set(true);
            for nested in 0..=NESTED_AS_THEY_ARE {
                assert!(flat_row(g, &row(nested)).unwrap().is_none(), "{nested}");
            }
            let size = |nested: usize| {
                let row = row(nested);
                let flat = flat_row(g, &row).unwrap().expect("written as one");
                assert!(stitchwort_core::value::conv(g, 0, &row, &flat).unwrap());
                assert!(flat_row(g, &flat).unwrap().is_none(), "written as one once");
                let term = stitchwort_core::value::quote_as_written(g, 0, &flat).unwrap();
                term.subterms().count()
            };
            let (four, eight) = (size(4), size(8));
            assert!(eight < four * 4, "{four} nodes, then {eight}");
        });
    }

    #[test]
    fn a_comp_over_no_abilities_is_data() {
        with_core(|e| {
            let g = &e.unifier();
            let no_op = data(g, Builtin::NoOp, Vec::new());
            let comp = data(
                g,
                Builtin::Comp,
                vec![no_op, Value::var_unmarked(0), nat(g)],
            );
            // `?e := Empty`, so the result is compared with the whole `Comp`.
            let (meta, left) = comp_in(g, comp.clone());
            assert!(unify(g, 1, &left, &comp).unwrap());
            assert!(solved_with(g, meta, Builtin::RowEmpty));
        });
    }

    #[test]
    fn a_partial_computation_never_fits_a_row_variable() {
        with_core(|e| {
            let g = &e.unifier();
            let delay = g
                .env
                .builtins()
                .primitive_id(Primitive::Delay)
                .expect("Delay");
            let partial = applied(Head::Def(delay), vec![nat(g)]);
            let (meta, left) = comp_in(g, nat(g));
            assert!(!unify(g, 0, &left, &partial).unwrap());
            assert!(unify_postponing(g, 0, &left, &partial).unwrap().is_none());
            assert!(g.meta_solution(meta).is_none());
        });
    }

    /// The classification `row_rule` shares with the instance search
    /// (`unify::rigid_head`): a quotient type is apart from `Comp`, but a
    /// `Quot.lift` stuck on an unknown may still compute to one.
    #[test]
    fn a_quotient_type_is_apart_and_a_stuck_lift_is_put_aside() {
        use stitchwort_core::QuotForm;
        with_core(|e| {
            let g = &e.unifier();
            let quotient = applied(
                Head::Quot(QuotForm::Type, ProofMark::Unknown),
                vec![nat(g), Value::var_unmarked(0)],
            );
            let (meta, left) = comp_in(g, quotient.clone());
            assert!(unify(g, 1, &left, &quotient).unwrap());
            assert!(solved_with(g, meta, Builtin::RowEmpty));

            let unknown = applied(Head::Meta(g.store.new_meta(span())), Vec::new());
            let mut args = vec![Value::var_unmarked(0); QuotForm::Lift.arity() - 1];
            args.push(unknown);
            let stuck = applied(Head::Quot(QuotForm::Lift, ProofMark::Unknown), args);
            assert_eq!(crate::unify::rigid_head(g, &stuck), None);
            let (meta, left) = comp_in(g, nat(g));
            let put_aside = unify_postponing(g, 1, &left, &stuck).unwrap();
            assert_eq!(put_aside.map(|p| p.len()), Some(1));
            assert!(g.meta_solution(meta).is_none());
        });
    }

    #[test]
    fn a_type_stuck_on_an_unknown_is_put_aside() {
        with_core(|e| {
            let g = &e.unifier();
            // `rowOp ?f`: a definition stuck on an unknown.
            let row_op = g.env.registry().def(Builtin::RowOp).expect("rowOp");
            let unknown = applied(Head::Meta(g.store.new_meta(span())), Vec::new());
            let stuck = applied(Head::Def(row_op), vec![unknown]);
            let (meta, left) = comp_in(g, nat(g));
            assert!(!unify(g, 0, &left, &stuck).unwrap());
            let put_aside = unify_postponing(g, 0, &left, &stuck).unwrap();
            assert_eq!(put_aside.map(|p| p.len()), Some(1));
            assert!(g.meta_solution(meta).is_none());
        });
    }

    /// The notes of the row unknowns made in one context share it (SW-9274);
    /// one made after the variables or their names changed has its own.
    #[test]
    fn row_unknowns_made_in_one_context_share_it() {
        with_core(|e| {
            let mut cx = Ctx::new(e, Span::NOWHERE);
            let row = data(&e.unifier(), Builtin::Row, Vec::new());
            let made_in = |cx: &Ctx| {
                let meta = fresh_row(cx);
                assert!(note_row_meta(cx, &row, &meta));
                let notes = e.attempt.row_metas.borrow();
                notes.last().expect("just noted").made_in.clone()
            };
            cx.bind("a", Value::Sort(Sort::Type(0)));
            let first = made_in(&cx);
            assert!(Rc::ptr_eq(&first, &made_in(&cx)));
            cx.bind("b", Value::Sort(Sort::Type(0)));
            let deeper = made_in(&cx);
            assert_eq!((first.env.len(), deeper.env.len()), (1, 2));
        });
    }

    /// The canonical-form invariant: a row with no abilities is `Empty`
    /// (docs/proposals/effect-polymorphism.md §5.C.2), so `ops_row` refuses
    /// `NoOp`.
    #[test]
    fn ops_row_refuses_no_abilities_and_accepts_an_ability() {
        with_core(|e| {
            let g = &e.unifier();
            let no_op = data(g, Builtin::NoOp, Vec::new());
            let res = Value::Sort(Sort::Type(0));
            // `Plus Nat NoOp`: one ability.
            let plus = data(g, Builtin::Plus, vec![nat(g), no_op.clone()]);
            assert!(matches!(ops_row(g, plus, res.clone()), Ok(Value::Ctor(..))));
            // `NoOp`: a debug build asserts, a release build reports it.
            let no_abilities = std::panic::AssertUnwindSafe(|| ops_row(g, no_op, res));
            if cfg!(debug_assertions) {
                assert!(std::panic::catch_unwind(no_abilities).is_err());
            } else {
                assert!(matches!(no_abilities(), Err(RowFault::NoAbilities)));
            }
            assert!(matches!(empty_row(g), Some(Value::Ctor(..))));
        });
    }
}
