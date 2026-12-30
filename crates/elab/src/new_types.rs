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
use stitchwort_core::{DataId, DefId, Icit, Term, Value};
use stitchwort_syntax::Diagnostic;
use stitchwort_syntax::ast::{self, BinOp, Decl, Expr, Name, NodeId};

use crate::Elaborator;
use crate::Global;
use crate::Result;
use crate::check::Ctx;
use crate::derive_ord::Src;
use crate::search::Item;

/// The name of the definition that records `with literals`.
pub(crate) const LITERALS: &str = "%literals";

/// The name of the definition that records `with arithmetic`.
pub(crate) const ARITHMETIC: &str = "%arithmetic";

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

/// The type of the value of `ty`, if `ty` is a `new` type.
pub(crate) fn base_of(cx: &Ctx, ty: &Value) -> Result<Option<Value>> {
    let Some((d, args)) = new_type_of(cx, ty)? else {
        return Ok(None);
    };
    Ok(Some(base(cx, d, &args)?))
}

impl Elaborator {
    /// Whether `new` type `d` was declared `with literals`.
    pub(crate) fn takes_literals(&self, d: DataId) -> bool {
        let key = format!("{}.{LITERALS}", self.data_key(d));
        self.scope.get(&key).is_some()
    }

    /// Whether `new` type `d` was declared `with arithmetic`.
    pub(crate) fn takes_arithmetic(&self, d: DataId) -> bool {
        let key = format!("{}.{ARITHMETIC}", self.data_key(d));
        self.scope.get(&key).is_some()
    }

    /// `T.%literals` or `T.%arithmetic` (`word`), the definition that
    /// records a word after `with`, so an importer sees it with the type.
    pub(crate) fn mark_new_type(
        &mut self,
        name: &Name,
        new_type: &ast::NewType,
        word: &str,
    ) -> Result<()> {
        let s = Src {
            span: new_type.span,
        };
        let name = format!("{}.{word}", name.text);
        let zero = Expr::Num(0u32.into(), new_type.span);
        self.definition(
            &s.signature(&name, s.var("Std.Nat"), false),
            &[s.equation(&name, Vec::new(), zero)],
        )
    }

    /// What `with arithmetic` declares beside `new` type `d`, declared by
    /// `decl`: the definition that records it, and for a base of `Nat` or
    /// `Int` the instance `T.%instAdd`, after the record's `T.ext`, which
    /// its laws are proved with.
    pub(crate) fn after_new_type(&mut self, decl: &Decl, d: DataId) -> Result<()> {
        let Decl::Data {
            name,
            ctors,
            new_type: Some(new_type),
            ..
        } = decl
        else {
            return Ok(());
        };
        let s = Src {
            span: new_type.span,
        };
        if !new_type.arithmetic {
            return Ok(());
        }
        let base_span = ctors[0].fields[0].ty.span();
        let kind = {
            let g = self.ev();
            let data = g.data(d);
            if !data.params().is_empty() {
                return Err(Diagnostic::error(
                    "E-TYPE-MISMATCH",
                    "`with arithmetic` is for a type without parameters",
                )
                .with_label(base_span, "its base is a parameter's type here"));
            }
            let base = force(&g, eval(&g, &[], &data.ctors()[0].fields[0].1)?)?;
            let builtins = g.env.builtins();
            let registry = g.env.registry();
            match &base {
                Value::Data(b, args) if args.is_empty() && Some(*b) == builtins.nat => Some(true),
                Value::Data(b, args)
                    if args.is_empty() && Some(*b) == registry.data(Builtin::Int) =>
                {
                    Some(true)
                }
                Value::Data(b, args)
                    if args.is_empty() && Some(*b) == registry.loaded_data(Builtin::Float) =>
                {
                    Some(false)
                }
                _ => None,
            }
        };
        let Some(has_add) = kind else {
            return Err(Diagnostic::error(
                "E-TYPE-MISMATCH",
                "`with arithmetic` needs a number underneath: `Nat`, `Int` or `Float`",
            )
            .with_label(base_span, "this isn't one of them")
            .with_note(
                "for other operations, write functions on the type, as `def T.combine (a b: T): T`",
            ));
        };
        self.mark_new_type(name, new_type, ARITHMETIC)?;
        if has_add && !self.unit.loading_prelude && self.has_member(d, "ext") {
            self.derive_new_type_add(&s, &name.text)?;
        }
        Ok(())
    }

    /// `Add T` for a `new` type over `Nat` or `Int`, its laws the base's
    /// through `T.ext`:
    ///
    /// ```text
    /// instance T.%instAdd: Std.Add T := {
    ///   zero = T Std.Add.zero,
    ///   add = a b => T (Std.Add.add a.value b.value),
    ///   zeroAdd = x => T.ext _ _ (Std.Add.zeroAdd x.value),
    ///   assoc = x y z => T.ext _ _ (Std.Add.assoc x.value y.value z.value),
    ///   comm = x y => T.ext _ _ (Std.Add.comm x.value y.value)
    /// }
    /// ```
    ///
    /// so `xs.sum`, `xs.sumBy f` and `Add.zero` work on `T`, and `Add.add a
    /// b` computes to what `a + b` is (`T (a.value + b.value)`).
    fn derive_new_type_add(&mut self, s: &Src, ty: &str) -> Result<()> {
        let value = |x: &str| Expr::Field(Box::new(s.var(x)), s.n("value"), NodeId::fresh());
        let wrap = |e: Expr| s.app(s.var(ty), vec![e]);
        let law = |names: &[&str], lemma: &str| {
            let args = names.iter().map(|x| value(x)).collect();
            let ext = s.app(
                s.var(&format!("{ty}.ext")),
                vec![
                    Expr::Hole(s.span),
                    Expr::Hole(s.span),
                    s.app(s.var(&format!("Std.Add.{lemma}")), args),
                ],
            );
            s.lam(names, ext)
        };
        let fields = vec![
            (s.n("zero"), wrap(s.var("Std.Add.zero"))),
            (
                s.n("add"),
                s.lam(
                    &["a", "b"],
                    wrap(s.app(s.var("Std.Add.add"), vec![value("a"), value("b")])),
                ),
            ),
            (s.n("zeroAdd"), law(&["x"], "zeroAdd")),
            (s.n("assoc"), law(&["x", "y", "z"], "assoc")),
            (s.n("comm"), law(&["x", "y"], "comm")),
        ];
        let body = Expr::Record {
            base: None,
            fields,
            span: s.span,
        };
        let instance = format!("{ty}.%instAdd");
        let signature = s.signature(&instance, s.app(s.var("Std.Add"), vec![s.var(ty)]), true);
        self.clear_metas();
        let result = self.definition(&signature, &[s.equation(&instance, Vec::new(), body)]);
        self.clear_metas();
        result
    }
}

/// How `T`'s constructor is written here, for a note.
fn written(cx: &Ctx, d: DataId) -> String {
    let short = cx.g().data(d).name().to_string();
    cx.e.ctor_qualified(d, 0).unwrap_or(short)
}

/// Which way a function goes between a `new` type and its field's type.
#[derive(Clone, Copy)]
enum Way {
    /// From the field's type to the `new` type, as its constructor does.
    In,
    /// From the `new` type to its field's type, as `.value` does.
    Out,
}

/// Whether `a` and `b`, with `level` variables in scope, are the same type. For
/// a message, so on steps of its own: running out is a no.
fn same(cx: &Ctx, level: usize, a: &Value, b: &Value) -> bool {
    let g = cx.g();
    let compared = (g.machine.budget).aside(crate::assume::side_limits(), || {
        stitchwort_core::value::conv(&g, level, a, b)
    });
    matches!(compared, Ok(true))
}

/// The `new` type that `expected` is, if `found` is the type it holds.
pub(crate) fn holding(cx: &Ctx, expected: &Value, found: &Value) -> Option<DataId> {
    let (d, args) = new_type_of(cx, expected).ok()??;
    let field = base(cx, d, &args).ok()?;
    same(cx, cx.level(), &field, found).then_some(d)
}

/// The functions of `new` type `d` (at `args`) that take one written
/// argument and go `way`, each with its last name: what to use where `d` hides
/// its constructor and `.value`. `Secret.reveal`, `Out`; `Secret.of`, `In`.
/// One that performs an ability, or gives an `Option`, isn't among them.
fn functions(cx: &Ctx, d: DataId, args: &[Value], way: Way) -> Result<Vec<(String, DefId)>> {
    let new_type = Value::Data(d, args.to_vec().into());
    let field = base(cx, d, args)?;
    let (from, to) = match way {
        Way::In => (field, new_type),
        Way::Out => (new_type, field),
    };
    let prefix = format!("{}.", cx.e.data_key(d));
    let mut members: Vec<String> = (cx.e.scope.keys())
        .filter_map(|key| key.strip_prefix(&prefix))
        .filter(|member| !member.contains('.') && !member.starts_with('%'))
        .map(str::to_string)
        .collect();
    members.sort_unstable();
    let g = cx.g();
    let mut found = Vec::new();
    for member in members {
        let key = format!("{prefix}{member}");
        let Some((Global::Def(id), _)) = cx.e.scope.get(&key) else {
            continue;
        };
        let def = g.def(id);
        if cx.e.scope.is_member(&key) || def.theorem() || def.instance() {
            continue;
        }
        let mut ty = force(&g, eval(&g, &[], def.ty())?)?;
        // Its type parameters are the type's own, in order.
        for arg in args {
            let Value::Pi(_, icit, _, cod, _) = &ty else {
                break;
            };
            if !icit.is_implicit() {
                break;
            }
            ty = force(&g, cod.apply(&g, arg.clone())?)?;
        }
        if let Value::Pi(_, Icit::Explicit, dom, cod, _) = &ty
            && same(cx, cx.level(), dom, &from)
            && same(cx, cx.level() + 1, &cod.apply(&g, cx.fresh_var(dom))?, &to)
        {
            found.push((member, id));
        }
    }
    Ok(found)
}

/// How to make a `T` of `arg`, as it is written here: `T arg`, or where `T`
/// hides its constructor the functions of its that do, `T.of arg`. `None`
/// if it has none.
fn wrapped(cx: &Ctx, d: DataId, args: &[Value], arg: &str) -> Result<Option<String>> {
    if cx.e.abstract_outside(d).is_none() {
        return Ok(Some(format!("`{} {arg}`", written(cx, d))));
    }
    let made: Vec<String> = (functions(cx, d, args, Way::In)?.iter())
        .map(|(_, f)| format!("`{} {arg}`", cx.e.write_item(Item::Def(*f))))
        .collect();
    Ok((!made.is_empty()).then(|| crate::scope::or_list(&made)))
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
    // One layer of `new` per call, and the layers nest as deep as a user
    // writes them: the recursion through `check_field` is bounded here.
    cx.g().machine.budget.nesting("elaborator")?;
    let field = base(cx, d, &args)?;
    if cx.e.takes_literals(d) {
        let value = check_field(cx, &field)?;
        return Ok(Some(Term::ctor(d, 0, vec![value])));
    }
    let ty = cx.show(expected);
    let error = cx.mismatch(expected, &field);
    Err(match wrapped(cx, d, &args, shown)? {
        Some(made) => error.with_note(format!(
            "a literal isn't {} on its own: write {made}",
            crate::a_type(&ty)
        )),
        None => error,
    })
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
/// `\`n.value\``. Where `T` hides these, its functions that do the same
/// (`Secret.of text`, `secret.reveal`). `None` when neither.
pub(crate) fn mismatch_note(
    cx: &mut Ctx,
    expr: &Expr,
    expected: &Value,
    e: &Diagnostic,
) -> Option<String> {
    if e.code != "E-TYPE-MISMATCH"
        || crate::numbers::literal(expr).is_some()
        || crate::numbers::decimal(expr).is_some()
        // A group's leaf has its own note; the group, a quantity's
        // arithmetic, has none to add (`numbers/quantity.rs`).
        || matches!(expr, Expr::Binary(op, ..) if crate::numbers::is_arith(*op))
        || matches!(expr, Expr::Neg(..))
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
        if e.value_of_new() != Some(d.0) {
            return None;
        }
        let arg = text.as_deref().unwrap_or("(…)");
        let made = wrapped(cx, d, &args, arg).ok()??;
        return Some(format!(
            "{} isn't {}: wrap it, {made}",
            crate::a_type(&found_shown),
            crate::a_type(&cx.show(expected))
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
    if !same(cx, cx.level(), &field, expected) {
        return None;
    }
    let expected_shown = cx.show(expected);
    let readers = if cx.e.abstract_outside(d).is_none() {
        vec!["value".to_string()]
    } else {
        let found = functions(cx, d, &args, Way::Out).ok()?;
        found.into_iter().map(|(member, _)| member).collect()
    };
    let read: Vec<String> = (readers.iter())
        .map(|f| format!("`{}.{f}`", name.text))
        .collect();
    (!read.is_empty()).then(|| {
        format!(
            "{} isn't {}: take its value, {}",
            crate::a_type(&found_shown),
            crate::a_type(&expected_shown),
            crate::scope::or_list(&read)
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
    // Both by exact key: a `new` type and its constructor share a short
    // name, and a qualified one means the type, so no written name could
    // pick the constructor.
    let type_key = cx.e.data_key(d);
    let ctor_key = Elaborator::member_key(&type_key, cx.g().data(d).ctors()[0].name.as_ref());
    let exact = |key: &str| format!("{}{key}", crate::scope::EXACT_KEY);
    let (ty, ctor) = (exact(&type_key), exact(&ctor_key));
    let var = |text: &str| Expr::Var(name(text.to_string()));
    let value = |e: &Expr| {
        Expr::Field(
            Box::new(Expr::Ann(Box::new(e.clone()), Box::new(var(&ty)), span)),
            name("value".into()),
            NodeId::fresh(),
        )
    };
    let end = match op {
        BinOp::RangeThrough => Expr::Binary(
            BinOp::Add,
            Box::new(value(b)),
            Box::new(Expr::Num(1u32.into(), b.span())),
            b.span(),
        ),
        _ => value(b),
    };
    let app = |f: Expr, x: Expr| Expr::App(Box::new(f), Box::new(x));
    let numbers = app(app(var("Std.List.range"), value(a)), end);
    let call = app(app(var("Std.List.map"), numbers), var(&ctor));
    crate::check::infer(cx, &call).map(Some)
}
