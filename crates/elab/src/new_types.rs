//! `type T = new B` (docs/proposals/microtypes-2.md, D3828 to D3830): a
//! record of one field, `value`, whose constructor is named as the type
//! (`Data::new_type`). The declaration, its name as a constructor, its
//! `Show`, `DecEq` and `Ord` are elsewhere (`lower/types.rs`, `scope.rs`,
//! the derivers); this file has its literals and the notes that say how to
//! get from `B` to `T` and back.
//!
//! A numeral or text literal where a `T` is expected is an error that names
//! the constructor (`write \`GuardId 10\``), unless `T` was declared `with
//! literals`: then it is `T` applied to the literal checked at `B`, as Lean's
//! `OfNat` makes a numeral the instance's value (D3829). The opt-in is kept
//! as a definition `T.%literals`, declared beside the type, so a module that
//! imports `T` sees it with the type's other names.

use num_bigint::BigUint;
use stitchwort_core::registry::Builtin;
use stitchwort_core::value::{eval, force};
use stitchwort_core::{DataId, Term, Value};
use stitchwort_syntax::Diagnostic;
use stitchwort_syntax::ast::{BinOp, Expr, Name, NodeId};

use crate::Elaborator;
use crate::Result;
use crate::check::Ctx;

/// The name of the definition that records `with literals`.
pub(crate) const LITERALS: &str = "%literals";

/// `expected`, forced, if it is a `new` type: the type and its arguments.
fn new_type_of(cx: &Ctx, expected: &Value) -> Result<Option<(DataId, Vec<Value>)>> {
    match force(&cx.g(), expected.clone())? {
        Value::Data(d, args) if cx.g().data(d).new_type() => Ok(Some((d, args.to_vec()))),
        _ => Ok(None),
    }
}

/// The type of `T`'s field at `args`, `T`'s parameters.
fn base(cx: &Ctx, d: DataId, args: &[Value]) -> Result<Value> {
    let g = cx.g();
    let field = &g.data(d).ctors()[0].fields[0].1;
    Ok(eval(&g, args, field)?)
}

impl Elaborator {
    /// Whether `new` type `d` was declared `with literals`.
    pub(crate) fn takes_literals(&self, d: DataId) -> bool {
        let key = format!("{}.{LITERALS}", self.data_key(d));
        self.scope.get(&key).is_some()
    }
}

/// How `T`'s constructor is written here, for a note.
fn written(cx: &Ctx, d: DataId) -> String {
    let short = cx.g().data(d).name().to_string();
    cx.e.ctor_qualified(d, 0).unwrap_or(short)
}

/// A literal where `new` type `T` is expected: with `with literals`, `T`
/// applied to `literal` checked at the field's type; without, the error
/// that names the constructor, `shown` being how the literal is written.
/// `None` when `expected` isn't a `new` type.
pub(crate) fn literal(
    cx: &mut Ctx,
    expected: &Value,
    shown: &str,
    check_field: impl FnOnce(&mut Ctx, &Value) -> Result<Term>,
) -> Result<Option<Term>> {
    let Some((d, args)) = new_type_of(cx, expected)? else {
        return Ok(None);
    };
    let field = base(cx, d, &args)?;
    if cx.e.takes_literals(d) {
        let value = check_field(cx, &field)?;
        return Ok(Some(Term::ctor(d, 0, vec![value])));
    }
    let ctor = written(cx, d);
    let ty = cx.show(expected);
    Err(cx.mismatch(expected, &field).with_note(format!(
        "a literal isn't a `{ty}` on its own: write `{ctor} {shown}`"
    )))
}

/// [`literal`] for the numeral `k`, or `-k`.
pub(crate) fn numeral(
    cx: &mut Ctx,
    k: &BigUint,
    negative: bool,
    expected: &Value,
) -> Result<Option<Term>> {
    let shown = if negative {
        format!("(-{k})")
    } else {
        k.to_string()
    };
    literal(cx, expected, &shown, |cx, field| {
        crate::numbers::check_literal(cx, k, negative, field)
    })
}

/// A note for a type mismatch at `expr`: where a `T` is expected and a
/// value of its field's type is given, `wrap it: \`GuardId n\``; where the
/// field's type is expected and a variable holding a `T` is given,
/// `\`n.value\``. `None` when neither.
pub(crate) fn mismatch_note(
    cx: &mut Ctx,
    expr: &Expr,
    expected: &Value,
    e: &Diagnostic,
) -> Option<String> {
    if e.code != "E-TYPE-MISMATCH"
        || crate::numbers::literal(expr).is_some()
        || matches!(expr, Expr::Str(..))
    {
        return None;
    }
    let (_, found_shown) = crate::check::mismatch_sides(e)?;
    let found_shown = found_shown.trim_end_matches('`').to_string();
    let text = match expr {
        Expr::Var(name) => Some(name.text.clone()),
        _ => None,
    };
    if let Ok(Some((d, args))) = new_type_of(cx, expected) {
        let field = base(cx, d, &args).ok()?;
        if cx.show(&field) != found_shown {
            return None;
        }
        let ctor = written(cx, d);
        let arg = match &text {
            Some(text) => text.clone(),
            None => "(…)".into(),
        };
        return Some(format!(
            "a `{found_shown}` isn't a `{}`: wrap it, `{ctor} {arg}`",
            cx.show(expected)
        ));
    }
    // The other way: a variable holding a `T` where its field's type is
    // expected.
    let Expr::Var(name) = expr else {
        return None;
    };
    let ty = match cx.local(&name.text).ok()? {
        Some((_, ty)) => ty,
        None => cx.types[cx.lookup(&name.text)?].clone(),
    };
    let (d, args) = new_type_of(cx, &ty).ok()??;
    let field = base(cx, d, &args).ok()?;
    let expected_shown = cx.show(expected);
    (cx.show(&field) == expected_shown).then(|| {
        format!(
            "a `{found_shown}` isn't a `{expected_shown}`: take its value, `{}.value`",
            name.text
        )
    })
}

/// Whether `ty` is a `new` type.
pub(crate) fn is_new_type(cx: &Ctx, ty: &Value) -> Result<bool> {
    Ok(new_type_of(cx, ty)?.is_some())
}

/// The `new` type over `Nat` (no parameters) that an end of the range
/// `a ..< b` has, if one does: found by inferring the ends and then
/// forgetting it, as `membership::container_kind` does, so the range is
/// elaborated once, whichever way it goes. An end that doesn't infer
/// decides nothing (its own error is reported when the range is built).
fn range_type(cx: &mut Ctx, a: &Expr, b: &Expr) -> Result<Option<DataId>> {
    let nat = crate::check::builtin_data(cx, Builtin::Nat)?;
    let snapshot = crate::undo::Snapshot::take(cx);
    let mut found = None;
    for end in [a, b] {
        // A numeral's type comes from its other end.
        if crate::numbers::literal(end).is_some() {
            continue;
        }
        let ty = match crate::check::infer(cx, end) {
            Ok((_, ty)) => ty,
            Err(e) if crate::undo::fatal(&e) => return Err(e),
            Err(_) => continue,
        };
        let Some((d, args)) = new_type_of(cx, &ty)? else {
            continue;
        };
        if args.is_empty()
            && matches!(force(&cx.g(), base(cx, d, &args)?)?, Value::Data(n, _) if n == nat)
        {
            found = Some(d);
            break;
        }
    }
    snapshot.restore(cx);
    Ok(found)
}

/// `a ..< b` and `a ..= b` where an end is a `new` type over `Nat` (no
/// parameters): the `Nat` range of the `.value`s, mapped through the
/// constructor, `(a.value ..< b.value).map T`. The other end is checked
/// at `T`, so a literal is `T`'s (the note, or `with literals`). `None`
/// when neither end has such a type: the ordinary range, whose messages
/// are unchanged.
pub(crate) fn range(cx: &mut Ctx, op: BinOp, a: &Expr, b: &Expr) -> Result<Option<(Term, Value)>> {
    let Some(d) = range_type(cx, a, b)? else {
        return Ok(None);
    };
    let span = a.span().to(b.span());
    let name = |text: String| Name { text, span };
    let ctor = written(cx, d);
    let var = |text: &str| Expr::Var(name(text.to_string()));
    let value = |e: &Expr| {
        Expr::Field(
            Box::new(Expr::Ann(Box::new(e.clone()), Box::new(var(&ctor)), span)),
            name("value".into()),
            NodeId::fresh(),
        )
    };
    let end = match op {
        BinOp::RangeThrough => Expr::Binary(
            BinOp::Add,
            Box::new(value(b)),
            Box::new(Expr::Num(1u32.into(), b.span())),
        ),
        _ => value(b),
    };
    let app = |f: Expr, x: Expr| Expr::App(Box::new(f), Box::new(x));
    let numbers = app(app(var("Std.List.range"), value(a)), end);
    let call = app(app(var("Std.List.map"), numbers), var(&ctor));
    crate::check::infer(cx, &call).map(Some)
}
