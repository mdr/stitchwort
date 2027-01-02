//! What is said of an ability that a lambda performs where the call it is given
//! to can't take it: the parameter refuses it, so advice about the enclosing
//! function is wrong.

use stitchwort_core::value::{Head, eval, force};
use stitchwort_core::{DefId, Icit, Value};
use stitchwort_syntax::ast::{BinOp, Expr};
use stitchwort_syntax::{Diagnostic, RowClash, Span};

use super::{
    HeadType, ParamSlot, ParamType, Row, ability_name, arg_value, call_param_types_at,
    closed_row_shown, comp_parts_at, head_and_args, head_type,
};
use crate::Global;
use crate::check::{Ctx, Result};
use crate::lift::within;
use crate::scope::Resolved;

/// A call's lambda argument that performs an ability its parameter's row hasn't
/// ([`find`]).
pub(super) struct RefusedIn<'a> {
    pub(super) name: String,
    /// What performs it.
    pub(super) at: Span,
    pub(super) head: &'a Expr,
    pub(super) args: Vec<&'a Expr>,
    pub(super) lambda: &'a Expr,
    pub(super) param: ParamType,
    /// Whether an operation is called (`State.modify`).
    pub(super) operation: bool,
}

/// Where `e` is [`super::not_allowed`]'s error for something in a lambda that the
/// call `expr` is given, as an argument or piped in: that lambda, with its
/// parameter.
pub(super) fn find<'a>(cx: &Ctx, e: &Diagnostic, expr: &'a Expr) -> Result<Option<RefusedIn<'a>>> {
    let Some(RowClash::Lacks(name)) = e.row_clash() else {
        return Ok(None);
    };
    let name = name.clone();
    let Some(at) = e.primary_span() else {
        return Ok(None);
    };
    let (call, piped) = match expr {
        Expr::Pipe(value, call) => (&**call, Some(&**value)),
        _ => (expr, None),
    };
    let (head, args) = head_and_args(call);
    let performs = |arg: &'a Expr| {
        let mut lambda = arg_value(arg);
        while let Expr::Bracketed(inner, _) = lambda {
            lambda = inner;
        }
        (matches!(lambda, Expr::Lam(..) | Expr::TypedLam(..)) && within(lambda.span(), at))
            .then_some(lambda)
    };
    // The types of the values piped in come after the arguments'.
    let given = args.iter().copied().chain(piped);
    let Some((i, lambda)) = (given.enumerate()).find_map(|(i, arg)| Some((i, performs(arg)?)))
    else {
        return Ok(None);
    };
    let of_operation = operation_param(cx, head)?;
    let operation = of_operation.is_some();
    let param = match of_operation {
        Some(param) => (i == 0).then_some(param),
        None => call_param_types_at(cx, head, &args, piped.iter().len())?
            .and_then(|types| types.into_iter().nth(i).flatten()),
    };
    Ok(param.map(|param| RefusedIn {
        name,
        at,
        head,
        args,
        lambda,
        param,
        operation,
    }))
}

/// The type of what `head` takes, if it is an operation, with its ability's
/// parameters as variables.
fn operation_param(cx: &Ctx, head: &Expr) -> Result<Option<ParamType>> {
    let Expr::Var(name) = head else {
        return Ok(None);
    };
    if !matches!(head_type(cx, name), HeadType::Op) {
        return Ok(None);
    }
    let Some((Global::Op(ability, op), _)) = cx.e.named(&name.text) else {
        return Ok(None);
    };
    let g = cx.g();
    let data = g.data(cx.e.tables.abilities[*ability].op_data);
    let (mut level, mut params, mut binders) = (cx.level(), Vec::new(), Vec::new());
    for (name, ty) in data.params() {
        let ty = eval(&g, &params, ty)?;
        params.push(cx.var_at(level, &ty));
        binders.push(name.clone());
        level += 1;
    }
    Ok(Some(ParamType {
        ty: eval(&g, &params, &data.ctors()[*op].fields[0].1)?,
        level,
        binders,
    }))
}

/// [`super::lambda_not_allowed`] for a call inferred where nothing is run, such as
/// the receiver in `(Emit.toList (() => …)).fst`: only the wording changes, since
/// what is tried next depends on the error.
#[cold]
#[inline(never)]
pub(crate) fn inferred(cx: &Ctx, e: Diagnostic, expr: &Expr) -> Result<Diagnostic> {
    if crate::undo::fatal(&e) || (e.refused_ability()).is_none_or(|refused| refused.by_parameter) {
        return Ok(e);
    }
    let Some(refused) = find(cx, &e, expr)? else {
        return Ok(e);
    };
    Ok(closed_row_told(cx, &e, &refused)?.unwrap_or(e))
}

/// `e` for a lambda whose parameter takes a function in a closed row
/// (`{Emit a}`); `None` for another parameter.
pub(super) fn closed_row_told(
    cx: &Ctx,
    e: &Diagnostic,
    refused: &RefusedIn<'_>,
) -> Result<Option<Diagnostic>> {
    let abilities = cx.e.attempt.lambda_rows.borrow().refused.clone();
    let Some(allowed) = closed_row_shown(cx, &refused.param, abilities.as_deref())? else {
        return Ok(None);
    };
    let name = &refused.name;
    let mut e = e.clone();
    e.labels[0].message = format!(
        "`{name}` isn't in the abilities of this lambda, which may perform only `{allowed}`"
    );
    // Adding the ability to the enclosing function's type can't help, so that
    // advice goes.
    e.notes.clear();
    if let Some(refused) = &mut e.detail_mut().refused_ability {
        refused.by_parameter = true;
    }
    let mut e = e.with_note(format!(
        "this is inside a lambda passed to a parameter that takes a function in \
         `{allowed}`: the lambda may perform those and no others, whatever the enclosing \
         function may; perform `{name}` before or after the call, or have the lambda \
         return what to do"
    ));
    if let Some((called, other)) = lets_others_through(cx, refused, &abilities.unwrap_or_default())
    {
        e.add_note(format!(
            "`{other}` is `{called}` for a function that performs other abilities too, and \
             lets them through: with it, the lambda may perform `{name}`"
        ));
    }
    Ok(Some(e))
}

/// The function called, whose parameter's row is closed, and one beside it in its
/// namespace that differs, by its type, in letting other abilities through
/// (`Emit.toList` and `Emit.toListIn`): it takes as many arguments, in the same
/// place a function that performs `abilities` and any others, and gives the same
/// type of result in those others. `None` unless there is just one.
fn lets_others_through(
    cx: &Ctx,
    refused: &RefusedIn<'_>,
    abilities: &[usize],
) -> Option<(String, String)> {
    let Expr::Var(name) = refused.head else {
        return None;
    };
    let HeadType::Def(called) = head_type(cx, name) else {
        return None;
    };
    // Aside, or its steps come off those of what this is tried for, and which
    // error is reported hangs on them.
    let look = || -> Result<Option<(String, String)>> {
        let Resolved::Found { key, .. } = cx.e.resolve(&name.text) else {
            return Ok(None);
        };
        let Some((family, _)) = key.rsplit_once('.') else {
            return Ok(None);
        };
        let prefix = format!("{family}.");
        let Stages { slots, gives, row } = stages(cx, called)?;
        let Some(place) = slots.iter().position(|s| s.level == refused.param.level) else {
            return Ok(None);
        };
        let (Value::Data(gives, _), None) = (gives, row) else {
            return Ok(None);
        };
        let mut found = Vec::new();
        for other in cx.e.scope.keys() {
            let member = other.strip_prefix(&prefix);
            if member.is_none_or(|m| m.contains(['.', '%'])) {
                continue;
            }
            let Some((Global::Def(id), _)) = cx.e.scope.get(other) else {
                continue;
            };
            if id == called || cx.g().def(id).theorem() || !crate::auto::visible(cx.e, id) {
                continue;
            }
            let theirs = stages(cx, id)?;
            let same = matches!((&theirs.gives, &theirs.row), (Value::Data(d, _), Some(row))
                if *d == gives && row.labels.is_empty() && row.tail.is_some());
            if !same || theirs.slots.len() != slots.len() {
                continue;
            }
            let taken = &theirs.slots[place];
            let Some(row) = first_row(cx, taken.level, &taken.ty)? else {
                continue;
            };
            if row.tail.is_some()
                && row.labels.len() == abilities.len()
                && row.labels.iter().all(|l| abilities.contains(&l.ability))
            {
                found.push(other.to_string());
            }
        }
        Ok(match &found[..] {
            [other] => Some((cx.e.shortest_written(key), cx.e.shortest_written(other))),
            _ => None,
        })
    };
    crate::reads::for_diagnostic(|| {
        crate::known_arms::uncounted_note(cx.e, || {
            let budget = &cx.e.kernel.machine.budget;
            budget.aside(crate::assume::side_limits(), look)
        })
    })
    .ok()
    .flatten()
}

/// A definition's explicit parameters, and the type of what it gives, with the row
/// if that is a computation's.
struct Stages {
    slots: Vec<ParamSlot>,
    gives: Value,
    row: Option<Row>,
}

fn stages(cx: &Ctx, id: DefId) -> Result<Stages> {
    let g = cx.g();
    let mut slots = Vec::new();
    let mut level = cx.level();
    let mut ty = force(&g, crate::kernel::def_ty(&g, id)?)?;
    while let Value::Pi(name, icit, dom, cod, _) = &ty {
        if *icit == Icit::Explicit {
            slots.push(ParamSlot {
                name: name.clone(),
                explicit: true,
                ty: (**dom).clone(),
                level,
                by_name: false,
            });
        }
        ty = force(&g, cod.apply(&g, cx.var_at(level, dom))?)?;
        level += 1;
    }
    let (gives, row) = match comp_parts_at(cx, level, &ty)? {
        Some((row, gives)) => (force(&g, gives)?, Some(row)),
        None => (ty, None),
    };
    Ok(Stages { slots, gives, row })
}

/// The row of the first computation that a function of type `ty` gives, with
/// `level` variables in scope.
fn first_row(cx: &Ctx, mut level: usize, ty: &Value) -> Result<Option<Row>> {
    let g = cx.g();
    let mut ty = force(&g, ty.clone())?;
    loop {
        if let Some((row, _)) = comp_parts_at(cx, level, &ty)? {
            return Ok(Some(row));
        }
        let Value::Pi(_, _, dom, cod, _) = ty else {
            return Ok(None);
        };
        ty = force(&g, cod.apply(&g, cx.var_at(level, &dom))?)?;
        level += 1;
    }
}

/// Whether what is at `at` in `lambda` can be run before the call that the lambda
/// is given to: it uses nothing bound in the lambda, and whether it runs isn't
/// decided there.
pub(super) fn runs_before(lambda: &Expr, at: Span) -> bool {
    let (mut here, mut bound) = (lambda, Vec::new());
    while here.span() != at {
        match here {
            Expr::Lam(names, ..) => bound.extend(names),
            Expr::TypedLam(name, ..) => bound.push(name),
            Expr::Binary(BinOp::And | BinOp::Or, ..) => return false,
            Expr::App(..)
            | Expr::Binary(..)
            | Expr::Bracketed(..)
            | Expr::Field(..)
            | Expr::Tuple(..)
            | Expr::List(..)
            | Expr::Interpolated(..) => {}
            _ => return false,
        }
        let mut inside = Vec::new();
        crate::proof_chain::sub_expressions(here, &mut inside);
        match inside.into_iter().find(|e| within(e.span(), at)) {
            Some(inner) => here = inner,
            None => return false,
        }
    }
    !(bound.iter()).any(|name| crate::lint::mentions_variable(here, &name.text))
}

/// `e`, that an ability appears twice in a row, where the call of `head` with
/// `args` is given a function that performs it beside the one whose the call
/// handles: `Fail.recover (why => Fail.fail …) (() => …)`, for
/// `(Text → {e} a) → (() → {Fail | e} a) → {e} a`. The `e` came from the first,
/// and that is the one to change; the error is found at the second.
pub(super) fn beside_the_handled(
    cx: &Ctx,
    e: Diagnostic,
    head: &Expr,
    args: &[&Expr],
) -> Result<Diagnostic> {
    let Some(RowClash::Twice(name)) = e.row_clash() else {
        return Ok(e);
    };
    let name = name.clone();
    let Some(at) = e.primary_span() else {
        return Ok(e);
    };
    let Some(types) = call_param_types_at(cx, head, args, 0)? else {
        return Ok(e);
    };
    // The rows of the functions it takes, each ending in a parameter of its own.
    let mut rows = Vec::new();
    for (arg, param) in args.iter().zip(types) {
        let Some(param) = param else { continue };
        if let Some(row) = first_row(cx, param.level, &param.ty)?
            && let Some(Value::Neutral(Head::Var(tail, ..), spine)) = &row.tail
            && spine.is_empty()
        {
            rows.push((arg_value(arg), *tail, row));
        }
    }
    let Some((handled, tail, row)) = (rows.iter()).find(|(arg, _, row)| {
        within(arg.span(), at) && row.labels.iter().any(|l| ability_name(cx, l) == name)
    }) else {
        return Ok(e);
    };
    let beside: Vec<Span> = (rows.iter())
        .filter(|(_, theirs, row)| theirs == tail && row.labels.is_empty())
        .map(|(arg, ..)| arg.span())
        .collect();
    let [beside] = beside[..] else {
        return Ok(e);
    };
    let only_fail = row.labels.len() == 1 && {
        let order = &cx.e.tables.abilities[row.labels[0].ability].order;
        !order.outside_library && order.path == "Std.Fail"
    };
    let handled = handled.span();
    let mut e = e;
    e.message = format!("this function may perform `{name}`, which the call handles in another");
    e.labels.clear();
    e.notes.clear();
    e.detail_mut().row_clash = None;
    let e = e
        .with_label(beside, format!("this may not perform `{name}`"))
        .with_label(
            handled,
            format!("the call handles `{name}` for this one only"),
        )
        .with_note(format!(
            "the call itself performs what its functions do, but for the `{name}` it handles: a \
             `{name}` from the other function would be one more in the same row, and a row has \
             each ability at most once"
        ));
    Ok(if only_fail {
        e.with_note(
            "to fail again, perhaps with another message, turn the failure into a value first: \
             `match Fail.toResult (() => …) with`, whose `Err why` arm may perform `Fail`",
        )
    } else {
        e
    })
}
