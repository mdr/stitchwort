//! `a ∪ b` and `a ∩ b`: `Union.union a b` and `Intersect.intersect a b`,
//! through the lawful interfaces of `std/Set/Operators.sw` (D3931,
//! docs/proposals/set-operators.md §3 C).
//!
//! Both sides have one type, as `++`'s do: the left is inferred (or checked
//! against what is expected) and the right checked against it. The
//! dictionary is found as `+` finds `Add`'s ([`crate::interfaces::method_call`]),
//! so with a global instance the term is the instance's function applied:
//! `a ∪ b` on two sets is `Set.union a b`, the same term as the call.
//!
//! `Map` and `List` have no instance, by design: `Map.union` keeps the first
//! map's value, and `xs ++ ys` isn't `ys ++ xs`, so neither commutes. Their
//! errors say so.

use stitchwort_core::registry::Builtin;
use stitchwort_core::value::{Head, force};
use stitchwort_core::{Term, Value};
use stitchwort_syntax::ast::{BinOp, Expr};
use stitchwort_syntax::{Diagnostic, Kind, Span};

use crate::Ctx;
use crate::check::{Result, check, infer, insert};

/// The interface and method an operator goes through.
fn through(op: BinOp) -> (&'static str, &'static str) {
    match op {
        BinOp::Union => ("Std.Union", "union"),
        _ => ("Std.Intersect", "intersect"),
    }
}

/// `a op b` (all of it written at `at`), `op` being `∪` or `∩`, against `expected` if given.
pub(crate) fn elaborate(
    cx: &mut Ctx,
    op: BinOp,
    a: &Expr,
    b: &Expr,
    at: Span,
    expected: Option<&Value>,
) -> Result<(Term, Value)> {
    let symbol = op.symbol();
    let (a, ty) = match expected {
        Some(t) if !is_unknown(cx, t)? => (check(cx, a, t)?, t.clone()),
        _ => {
            let (a, ty) = infer(cx, a)?;
            insert(cx, a, ty)?
        }
    };
    let b = if is_unknown(cx, &ty)? {
        let (b, other) = infer(cx, b)?;
        let (b, other) = insert(cx, b, other)?;
        if !cx.unify(&ty, &other)? {
            return Err(cx.error(
                "E-TYPE-MISMATCH",
                format!("the two sides of `{symbol}` have different types"),
                format!("this is {}", shown(cx, &other)),
            ));
        }
        b
    } else {
        check(cx, b, &ty)?
    };
    if is_unknown(cx, &ty)? {
        return Err(cx
            .error(
                "E-CANNOT-INFER",
                format!("can't tell what `{symbol}` joins here"),
                "nothing here says what type the two sides are",
            )
            .with_kind(Kind::CannotInfer)
            .with_note("give one side a type: `(a: Set Nat) ∪ b`"));
    }
    let (path, field) = through(op);
    let Some(interface) = crate::interfaces::library_interface(cx.e, path) else {
        return Err(cx
            .error(
                "E-UNKNOWN-NAME",
                format!(
                    "`{symbol}` needs the library's `{}`",
                    path.trim_start_matches("Std.")
                ),
                "here",
            )
            .with_kind(Kind::UnknownName));
    };
    let term = crate::interfaces::method_call(cx, interface, field, &ty, vec![a, b], Some(at))
        .map_err(|e| no_instance_note(cx, op, &ty, e))?;
    // Where the instance is known, the term is its function applied.
    if let (Term::Def(id), _) = term.spine() {
        cx.e.note_operator(at, *id);
    }
    Ok((term, ty))
}

fn is_unknown(cx: &Ctx, ty: &Value) -> Result<bool> {
    Ok(matches!(
        force(&cx.g(), ty.clone())?,
        Value::Neutral(Head::Meta(_), _)
    ))
}

fn shown(cx: &Ctx, ty: &Value) -> String {
    let ty = cx.show(ty);
    format!("{} `{ty}`", crate::article(&ty))
}

/// `E-INSTANCE-NONE` with why a map or a list has none, or how a type gets
/// the operator.
fn no_instance_note(cx: &Ctx, op: BinOp, ty: &Value, e: Diagnostic) -> Diagnostic {
    if e.code != "E-INSTANCE-NONE" {
        return e;
    }
    let symbol = op.symbol();
    let (interface, field) = through(op);
    let interface = interface.trim_start_matches("Std.");
    let g = cx.g();
    let head = match force(&g, ty.clone()) {
        Ok(Value::Data(d, _)) => Some(d),
        _ => None,
    };
    let registry = g.env.registry();
    let is = |b: Builtin| head.is_some() && registry.loaded_data(b) == head;
    if is(Builtin::Map) {
        let function = if op == BinOp::Union {
            "write `a.union b`, or `a.unionWith b f` to combine the values"
        } else {
            "write `a.intersectWith b f`, saying which value to keep"
        };
        return e.with_note(format!(
            "`Map.union` keeps the first map's value where both have a key, so the order \
             matters and `{symbol}` promises it doesn't: maps have no `{interface}` instance; \
             {function}, or `{symbol}` on their `keySet`s"
        ));
    }
    if is(Builtin::List) {
        return e.with_note(format!(
            "a list has no `{interface}` instance: `xs ++ ys` and `ys ++ xs` are different \
             lists, and `{symbol}` promises the order doesn't matter; join lists with `++`, or \
             make them sets (`xs.toSet {symbol} ys.toSet`)"
        ));
    }
    e.with_note(format!(
        "`{symbol}` is `{interface}.{field}`, from the `{interface}` instance for the operands' \
         type (std/Set/Operators.sw)"
    ))
}
