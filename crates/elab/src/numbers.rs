//! Numbers: literals at `Nat` and `Int`, and arithmetic and comparisons, which
//! are typed a *group* at a time (docs/proposals/integers.md, "Literals" and
//! "Numeric expressions").
//!
//! A group is a maximal tree of `+ - * / %` and prefix `-`, or a comparison
//! (`=`, `!=`, `==`, `<`, `<=`) with the trees on both sides. Everything else
//! in it is a *leaf*. The group gets one operand type `T`, decided by, in
//! order (D732, docs/proposals/float.md §2.4): the expected type, the leaves
//! without literals, a prefix `-` (which makes an otherwise undecided group
//! `Int`, unless it has a decimal or exponent literal), the other leaves,
//! and finally a default, at the end of the declaration: `Float` for a group
//! with a decimal or exponent literal, else `Nat`
//! (docs/proposals/rat-default-decimals.md §4.1). A decimal is a bare
//! literal like a numeral: it waits for the group's type. The leaves are only *typed* out of order:
//! the term built keeps every leaf in its place, so evaluation is still left
//! to right.
//!
//! The library's `Rat` isn't a number kind here: its `+ - *`, prefix `-`
//! and `<` are its instances', as on any type with them. What it adds is
//! numerals, decimals read exactly, and `/` (`Rat.div`).

use std::cell::Cell;
use std::rc::Rc;
use stitchwort_core::Ev;

use num_bigint::BigUint;
use stitchwort_core::budget::with_commas;
use stitchwort_core::registry::Builtin;
use stitchwort_core::value::{Head, eval, force};
use stitchwort_core::{DataId, DefId, Icit, Sort, Term, Value};
use stitchwort_syntax::ast::{BinOp, Expr, NeForm, NegForm};
use stitchwort_syntax::{Diagnostic, Kind as ErrorKind, Span};

mod quantity;

use crate::check::{
    Ctx, PASS, Result, builtin_ctor, builtin_data, builtin_def, check, infer, insert, nat,
};

/// A metavariable that became `Nat` (or the decimal default) because the
/// ladder's `apply_default` found nothing else said what it was:
/// remembered so that a later mismatch can say why (the "defaulted
/// literal" note), and so that `queue::kept_receiver` can assert no
/// default was applied inside a kept receiver.
pub(crate) struct Defaulted {
    meta: usize,
    span: Span,
    /// The literal, or `None` for a number group defaulted as a whole.
    literal: Option<Written>,
    /// For a group, the literals in it that took the group's type.
    leaves: Vec<HeaderLiteral>,
}

/// The literals on their own in a number group, at any depth, each made
/// `made` (the group's default) by it.
fn leaf_literals(expr: &Expr, made: &'static str, other: &'static str) -> Vec<HeaderLiteral> {
    // Depth: one frame for each level of the written expression (`Binary`'s
    // sides, `Neg`'s inside). A long `1 + 1 + …` is as deep as it is long,
    // though the parser reads it in a loop: the lowering's stack guard, and
    // the elaborator's on the way to this group, bound it.
    let text = if let Some((k, false)) = literal(expr) {
        k.to_string()
    } else if let Some((text, false)) = decimal(expr) {
        text.to_owned()
    } else {
        return match expr {
            Expr::Binary(_, a, b, _) => {
                let mut all = leaf_literals(a, made, other);
                all.extend(leaf_literals(b, made, other));
                all
            }
            Expr::Neg(inner, _, _) => leaf_literals(inner, made, other),
            _ => Vec::new(),
        };
    };
    vec![HeaderLiteral {
        span: expr.span(),
        text,
        made,
        other,
    }]
}

/// A defaulted literal as written.
enum Written {
    /// A whole numeral, made `Nat`.
    Whole(BigUint),
    /// A decimal or exponent literal, with its sign, made the
    /// [`DECIMAL_DEFAULT`].
    Decimal(String),
}

#[cfg(test)]
impl Defaulted {
    /// `meta` made `Nat` for a literal at `span`.
    pub(crate) fn literal(meta: usize, span: Span, k: u32) -> Self {
        Defaulted {
            meta,
            span,
            literal: Some(Written::Whole(k.into())),
            leaves: Vec::new(),
        }
    }
}

/// What a decimal or exponent literal can default to.
#[derive(Clone, Copy, PartialEq, Eq)]
#[expect(
    dead_code,
    reason = "`Float` is the alternative default, kept selectable here"
)]
enum DecimalDefault {
    Float,
    Rat,
}

/// The type a decimal or exponent literal (and a group with one) takes when
/// nothing in its declaration says one: `Rat`, exactly the number written
/// (D4004); anything `Float` in sight is found first. It is tried before
/// `Nat`'s default, so `let a := 1; let b := 0.5; a + b` is on it
/// (docs/proposals/rat-default-decimals.md §4.1-4.2).
const DECIMAL_DEFAULT: DecimalDefault = DecimalDefault::Rat;

impl DecimalDefault {
    fn name(self) -> &'static str {
        match self {
            DecimalDefault::Float => "Float",
            DecimalDefault::Rat => "Rat",
        }
    }

    /// The other type a decimal may be, for the "write `(0.5: Rat)`" note.
    fn other(self) -> &'static str {
        match self {
            DecimalDefault::Float => "Rat",
            DecimalDefault::Rat => "Float",
        }
    }

    /// Whether `d` is this default's type, loaded, and `written` is how the
    /// type is named: for the printer, which shows the type a decimal
    /// literal took by its short name though the file may never have named
    /// it (it wrote the literal), as it shows a prelude type.
    pub(crate) fn named(self, e: &crate::Elaborator, written: &str, d: DataId) -> bool {
        let registry = e.kernel.env.registry();
        let data = match self {
            DecimalDefault::Float => registry.loaded_data(Builtin::Float),
            DecimalDefault::Rat => registry.loaded_data(Builtin::Rat),
        };
        written == self.name() && data == Some(d)
    }

    fn data(self, cx: &Ctx) -> Result<DataId> {
        match self {
            DecimalDefault::Float => float_data(cx),
            DecimalDefault::Rat => {
                (cx.g().env.registry().loaded_data(Builtin::Rat)).ok_or_else(|| {
                    Diagnostic::unknown_name(
                        "a decimal literal needs the library's `Rat`, which isn't loaded",
                    )
                    .with_label(cx.span, "this decimal")
                })
            }
        }
    }
}

/// The [`DECIMAL_DEFAULT`] type.
pub(crate) fn decimal_default(cx: &Ctx) -> Result<Value> {
    Ok(Value::Data(DECIMAL_DEFAULT.data(cx)?, Vec::new().into()))
}

/// The type a method on a decimal literal is looked up on, as a whole
/// numeral's is `Nat` (`dot.rs`, `receiver_type`).
pub(crate) fn decimal_receiver(cx: &Ctx) -> Result<DataId> {
    DECIMAL_DEFAULT.data(cx)
}

/// Whether `written` names `d`, the type a decimal literal defaults to
/// ([`DecimalDefault::named`]).
pub(crate) fn decimal_default_named(e: &crate::Elaborator, written: &str, d: DataId) -> bool {
    DECIMAL_DEFAULT.named(e, written, d)
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    Nat,
    Int,
    /// The library's `Float` (std/Float/Float.sw), a double.
    Float,
}

impl Kind {
    fn name(self) -> &'static str {
        match self {
            Kind::Nat => "a `Nat`",
            Kind::Int => "an `Int`",
            Kind::Float => "a `Float`",
        }
    }
}

/// What a type is, as far as numbers are concerned.
enum Class {
    Num(Kind),
    /// An unsolved metavariable: defaulting may still settle it.
    Unknown,
    /// Any other type, including a user's own type named `Int`.
    Other,
}

/// Classifies `ty`, after substituting solved metavariables. Definitions
/// such as `Price = Int` are already unfolded by evaluation.
fn classify(cx: &Ctx, ty: &Value) -> Result<Class> {
    let g = cx.g();
    Ok(match cx.form(ty)? {
        Value::Data(d, params) if params.is_empty() && Some(d) == g.env.builtins().nat => {
            Class::Num(Kind::Nat)
        }
        Value::Data(d, params)
            if params.is_empty() && Some(d) == g.env.registry().data(Builtin::Int) =>
        {
            Class::Num(Kind::Int)
        }
        Value::Data(d, params)
            if params.is_empty() && Some(d) == g.env.registry().loaded_data(Builtin::Float) =>
        {
            Class::Num(Kind::Float)
        }
        Value::Neutral(Head::Meta(_), _) => Class::Unknown,
        _ => Class::Other,
    })
}

fn num_type(cx: &Ctx, kind: Kind) -> Result<Value> {
    let d = match kind {
        Kind::Nat => nat(cx)?,
        Kind::Int => builtin_data(cx, Builtin::Int)?,
        Kind::Float => float_data(cx)?,
    };
    Ok(Value::Data(d, Vec::new().into()))
}

/// The library's `Float`, which a decimal literal loads (its references
/// include `Std.Float`, `module.rs`).
fn float_data(cx: &Ctx) -> Result<DataId> {
    cx.g()
        .env
        .registry()
        .loaded_data(Builtin::Float)
        .ok_or_else(|| {
            Diagnostic::unknown_name("this needs the library's `Std.Float`, which isn't loaded")
                .with_label(cx.span, "here")
        })
}

/// One of the library's `Float` definitions.
fn float_def(cx: &Ctx, b: Builtin) -> Result<DefId> {
    cx.g().env.registry().loaded_def(b).ok_or_else(|| {
        Diagnostic::unknown_name(format!("this needs the library's `{}`", b.name()))
            .with_label(cx.span, "here")
    })
}

/// Whether `ty` is the library's `Rat` (std/Rat/Rat.sw), found by its
/// registered identity, so a user's own type named `Rat` isn't. `Rat` isn't
/// one of the [`Kind`]s: its `+ - *`, prefix `-` and `<` go through its
/// instances as any other type's do; only its numerals, decimals and `/`
/// are built here (docs/proposals/rat-literals.md).
fn is_rat(cx: &Ctx, ty: &Value) -> Result<bool> {
    let g = cx.g();
    let Some(rat) = g.env.registry().loaded_data(Builtin::Rat) else {
        return Ok(false);
    };
    Ok(matches!(force(&g, ty.clone())?, Value::Data(d, params) if d == rat && params.is_empty()))
}

/// One of the library's `Rat` definitions, loaded with `Rat` itself.
fn rat_def(cx: &Ctx, b: Builtin) -> Result<DefId> {
    cx.g().env.registry().loaded_def(b).ok_or_else(|| {
        Diagnostic::unknown_name(format!("this needs the library's `{}`", b.name()))
            .with_label(cx.span, "here")
    })
}

/// The error for `%` on `Rat`, which has no remainder.
fn rat_remainder(cx: &Ctx) -> Diagnostic {
    cx.error(
        "E-TYPE-MISMATCH",
        "`%` isn't defined on `Rat`",
        "this is on `Rat`",
    )
    .with_note("`/` on `Rat` is exact, so there is no remainder")
}

/// The title for an operator that the type doesn't have: the std number
/// types that have it out of the box, in the order "Numbers" in
/// docs/syntax.md gives them (`Nat`, `Int`, `Float`, `Rat`).
///
/// The instances can't be the source: `+`, `-`, `*`, `<` and `<=` work on
/// any type with the instance, including a type whose instance is in a file
/// that isn't loaded, and the loaded ones include pairs, lists and the
/// like. So this is std's static list of number types: `+ - * / < <=` on
/// all four, and `%` on all but `Rat`. A custom type's own instance is the
/// notes' business ("on other types `+` is `Add.add`, ...").
fn operator_title(op: &str) -> String {
    if op == "%" {
        "`%` works on `Nat`, `Int` and `Float`".to_string()
    } else {
        format!("`{op}` works on `Nat`, `Int`, `Float` and `Rat`")
    }
}

/// The title for a prefix `-` that the type doesn't have: `Nat` has no
/// negatives, and nor has `Float` a `Neg` instance, but its `-x` is a
/// primitive.
fn neg_title() -> String {
    "prefix `-` works on `Int`, `Float` and `Rat`".to_string()
}

// Literals

/// `k` or `-k`, for a numeral `k`: the number, whether it's negative, and
/// where it is.
pub(crate) fn literal(expr: &Expr) -> Option<(&BigUint, bool)> {
    match expr {
        Expr::Num(k, _) => Some((k, false)),
        Expr::Neg(inner, _, _) => match &**inner {
            Expr::Num(k, _) => Some((k, true)),
            _ => None,
        },
        _ => None,
    }
}

/// `d` or `-d`, for a decimal or exponent literal `d`: its text, and
/// whether it's negative.
pub(crate) fn decimal(expr: &Expr) -> Option<(&str, bool)> {
    match expr {
        Expr::Float(d, _) => Some((d, false)),
        Expr::Neg(inner, _, _) => match &**inner {
            Expr::Float(d, _) => Some((d, true)),
            _ => None,
        },
        _ => None,
    }
}

/// Whether `expr` is a literal on its own, `k`, `d`, `-k` or `-d`: it takes
/// its type from where it's used.
pub(crate) fn any_literal(expr: &Expr) -> bool {
    literal(expr).is_some() || decimal(expr).is_some()
}

/// The double a decimal literal stands for: the decimal value, correctly
/// rounded (ties to even), by Rust's `str::parse::<f64>`. Refused when it
/// overflows to an infinity, or when it isn't zero but rounds to zero
/// (docs/proposals/float.md §2.3). `negative` is only for the message: the
/// literal's own text has no sign.
fn decimal_bits(cx: &Ctx, text: &str, negative: bool) -> Result<u64> {
    let value: f64 = text
        .parse()
        .expect("the lexer only makes decimal and exponent literals");
    if value.is_infinite() {
        return Err(cx
            .error(
                "E-FLOAT-LITERAL",
                format!(
                    "`{}{text}` is too large for a `Float`",
                    if negative { "-" } else { "" }
                ),
                "this would be an infinity",
            )
            .with_note(if negative {
                "write `-Float.infinity` if an infinity is meant"
            } else {
                "write `Float.infinity` if an infinity is meant"
            }));
    }
    let mantissa = text.split(['e', 'E']).next().unwrap_or(text);
    if value == 0.0 && mantissa.bytes().any(|b| (b'1'..=b'9').contains(&b)) {
        let zero = if negative { "-0.0" } else { "0.0" };
        return Err(cx
            .error(
                "E-FLOAT-LITERAL",
                format!(
                    "`{}{text}` is too small for a `Float`: it would be `{zero}`",
                    if negative { "-" } else { "" }
                ),
                "this isn't zero, but the nearest double is",
            )
            .with_note(format!("write `{zero}` if zero is meant")));
    }
    Ok(value.to_bits())
}

/// The double a whole literal `k` stands for at `Float`: exactly `k`, or
/// refused if `k` isn't a double (a whole literal reads as exact, so it
/// isn't rounded; docs/proposals/float.md §2.3).
fn whole_bits(cx: &Ctx, k: &BigUint, negative: bool) -> Result<u64> {
    let sign = if negative { "-" } else { "" };
    let value: f64 = k.to_string().parse().expect("digits are a valid `f64`");
    if value.is_infinite() {
        return Err(cx
            .error(
                "E-FLOAT-LITERAL",
                format!("`{sign}{k}` is too large for a `Float`"),
                "this would be an infinity",
            )
            .with_note("write `Float.infinity` if an infinity is meant"));
    }
    // Rust prints a double with a precision exactly, so this is the whole
    // number the double is.
    let show = |x: f64| format!("{x:.0}");
    if show(value) != k.to_string() {
        let (below, above) = if show(value).parse::<BigUint>().is_ok_and(|v| v > *k) {
            (value.next_down(), value)
        } else {
            (value, value.next_up())
        };
        return Err(cx
            .error(
                "E-FLOAT-LITERAL",
                format!("`{sign}{k}` isn't exactly a `Float`"),
                format!(
                    "the nearest are `{sign}{}` and `{sign}{}`",
                    show(below),
                    show(above)
                ),
            )
            .with_note(format!(
                "a whole number reads as exact; write one of those, or `{sign}{k}.0` to ask for rounding"
            )));
    }
    Ok(value.to_bits())
}

/// The term for the double with `bits`, as a literal (`{ bits = k, valid =
/// Eq.refl True }`, the record the kernel's float rules build), negated by
/// `Float.neg` if `negative`: so `-0` at `Float` is `-0.0`, as in JS.
fn float_term(cx: &Ctx, bits: u64, negative: bool) -> Result<Term> {
    let term = stitchwort_core::float::literal_term(float_data(cx)?, bits);
    Ok(if negative {
        Term::app(Term::Def(float_def(cx, Builtin::FloatNeg)?), term)
    } else {
        term
    })
}

/// Checks the decimal literal `text` (or its negation) against `expected`:
/// a `Float`, a `Rat`, or a `new` type over one. An unknown type it waits
/// for ([`queue_decimal`]).
pub(crate) fn check_decimal(
    cx: &mut Ctx,
    text: &str,
    negative: bool,
    expected: &Value,
) -> Result<Term> {
    match classify(cx, expected)? {
        Class::Num(Kind::Float) => {}
        Class::Unknown => return queue_decimal(cx, text, negative, expected),
        Class::Other if let Some(term) = rat_decimal(cx, text, negative, expected)? => {
            return Ok(term);
        }
        Class::Other
            if let Some(term) = {
                // The layers of `new` types nest as deep as a user writes them.
                cx.g().machine.budget.nesting(PASS)?;
                let shown = if negative {
                    format!("(-{text})")
                } else {
                    text.to_string()
                };
                crate::new_types::literal(cx, expected, &shown, |cx, field| {
                    check_decimal(cx, text, negative, field)
                })?
            } =>
        {
            return Ok(term);
        }
        Class::Num(kind @ (Kind::Nat | Kind::Int)) => {
            let (from, v, float) = match kind {
                Kind::Nat => ("a `Nat`", "n", "Float.ofNat"),
                _ => ("an `Int`", "i", "Float.ofInt"),
            };
            return Err(cx
                .mismatch(expected, &decimal_default(cx)?)
                .with_note(format!(
                    "a decimal or exponent literal is a `Rat` or a `Float`; {from} becomes one \
                 with `.toRat` or `{float}`, as in `{v}.toRat` or `{float} {v}`"
                )));
        }
        _ => {
            return Err(cx
                .mismatch(expected, &decimal_default(cx)?)
                .with_note("a decimal or exponent literal is a `Rat` or a `Float`"));
        }
    }
    float_term(cx, decimal_bits(cx, text, negative)?, negative)
}

/// A decimal literal with nothing expected: it waits for its type, a new
/// unknown, as a numeral does (`check::infer_number`).
pub(crate) fn infer_decimal(cx: &mut Ctx, text: &str) -> Result<(Term, Value)> {
    let ty = Value::Neutral(Head::Meta(cx.metas().new_meta(cx.span)), Default::default());
    let term = check_decimal(cx, text, false, &ty)?;
    Ok((term, ty))
}

/// The decimal literal `text` (or its negation) checked against
/// `expected`, whose head is an unknown, waits for it as a numeral does
/// ([`queue_number`]). Resumed, it is [`check_decimal`] at the type now
/// known; its default, in the ladder before `Nat`'s, is the
/// [`DECIMAL_DEFAULT`].
fn queue_decimal(cx: &mut Ctx, text: &str, negative: bool, expected: &Value) -> Result<Term> {
    let decimal = Decimal {
        text: text.into(),
        negative,
        expected: expected.clone(),
        span: cx.span,
    };
    crate::queue::queue_without_error(cx, Rc::new(decimal), expected.clone(), expected.clone())
}

/// A decimal literal waiting for its type ([`queue_decimal`]).
struct Decimal {
    text: Rc<str>,
    negative: bool,
    expected: Value,
    span: Span,
}

impl Decimal {
    fn written(&self) -> String {
        if self.negative {
            format!("-{}", self.text)
        } else {
            self.text.to_string()
        }
    }
}

impl crate::queue::Check for Decimal {
    fn display(&self, _cx: &Ctx) -> Option<String> {
        Some(self.written())
    }

    fn stuck_error(&self, _e: &crate::Elaborator, _blocker: Option<usize>) -> Option<Diagnostic> {
        Some(
            Diagnostic::cannot_infer(format!(
                "can't tell what type the number `{}` is",
                self.written()
            ))
            .with_label(self.span, "nothing here says what type it should have"),
        )
    }

    fn resume(&self, cx: &mut Ctx) -> Result<crate::queue::Resumed> {
        let term = check_decimal(cx, &self.text, self.negative, &self.expected)?;
        Ok(crate::queue::Resumed::Done(term))
    }

    fn default_priority(&self) -> Option<crate::queue::Priority> {
        Some(crate::queue::Priority::Decimal)
    }

    fn apply_default(&self, cx: &mut Ctx) -> Result<bool> {
        debug_assert!(
            cx.e.attempt.queue.settling(),
            "a decimal literal was defaulted before the end (invariant 7)"
        );
        let meta = head_meta(cx, &self.expected)?;
        if !cx.unify(&decimal_default(cx)?, &self.expected)? {
            return Ok(false);
        }
        if let Some(meta) = meta {
            cx.e.attempt.defaulted.borrow_mut().push(Defaulted {
                meta,
                span: self.span,
                literal: Some(Written::Decimal(self.written())),
                leaves: Vec::new(),
            });
        }
        Ok(true)
    }
}

/// Checks the literal `k` (or `-k`) against `expected`: a `Nat` is the
/// number, an `Int` is `OfNat k` or `NegSucc (k - 1)` (and `-0` is
/// `OfNat 0`). An unknown type becomes `Nat` (or `Int`, for `-k`).
pub(crate) fn check_literal(
    cx: &mut Ctx,
    k: &BigUint,
    negative: bool,
    expected: &Value,
) -> Result<Term> {
    check_literal_with(cx, k, negative, expected, || Rc::new(k.clone()))
}

/// [`check_literal`], with `shared` giving the number as a `Nat`'s term
/// holds it: a waiting literal ([`Number`]) shares the one it keeps.
fn check_literal_with(
    cx: &mut Ctx,
    k: &BigUint,
    negative: bool,
    expected: &Value,
    shared: impl FnOnce() -> Rc<BigUint>,
) -> Result<Term> {
    match classify(cx, expected)? {
        Class::Num(Kind::Nat) if negative => Err(negative_nat()
            .with_label(cx.span, "this is negative, but a `Nat` is expected here")
            .with_generic_note("use an `Int` for numbers that can be negative")),
        Class::Num(Kind::Nat) => Ok(Term::Nat(shared())),
        Class::Num(Kind::Int) => int_literal(cx, k, negative),
        Class::Num(Kind::Float) => float_term(cx, whole_bits(cx, k, negative)?, negative),
        // `-k` can only be an `Int` or a `Float`, and is an `Int` at once,
        // as a group with a `-` is (step 3 of `group_in`).
        Class::Unknown if negative => {
            let found = num_type(cx, Kind::Int)?;
            if !cx.unify(&found, expected)? {
                return Err(cx.mismatch(expected, &found));
            }
            int_literal(cx, k, true)
        }
        Class::Unknown => queue_number(cx, k, expected),
        Class::Other => {
            if let Some(term) = fin_literal(cx, k, negative, expected)? {
                return Ok(term);
            }
            if let Some(term) = safe_literal(cx, k, negative, expected)? {
                return Ok(term);
            }
            if let Some(term) = rat_literal(cx, k, negative, expected)? {
                return Ok(term);
            }
            if let Some(term) = crate::new_types::numeral(cx, k, negative, expected)? {
                return Ok(term);
            }
            if let Some(term) = ring_literal(cx, k, negative, expected)? {
                return Ok(term);
            }
            let found = num_type(cx, if negative { Kind::Int } else { Kind::Nat })?;
            let e = cx
                .mismatch(expected, &found)
                .with_generic_note("a numeral is a number type's (`Nat`, `Int`, `Fin`, `Rat`, …) or a `CommutativeRing` type's");
            let shown = || format!("{}{k}", if negative { "-" } else { "" });
            let e = match cx.wrapping_note(shown, expected, &found) {
                Some(note) => e.with_note(note),
                None => e,
            };
            // Where the type has `Add` (generic code, a user's `Point`), say
            // what to write instead (docs/proposals/interfaces.md §5.13).
            if let Some(add) = crate::interfaces::library_interface(cx.e, "Std.Add")
                && crate::interfaces::findable(
                    cx,
                    &Value::Data(add, vec![expected.clone()].into()),
                )?
                .is_none()
            {
                return Err(
                    e.with_note("for another type's zero or one, write `Add.zero` or `Mul.one`")
                );
            }
            Err(e)
        }
    }
}

/// K4 (docs/proposals/postponement.md §5.4): the literal `k` checked against
/// `expected`, whose head is an unknown, waits for it instead of making it
/// `Nat` at once. It keeps only its syntax, the number. Resumed, it is
/// [`check_literal`] at the type now known (a `Nat`, an `Int`, a `Float`, a
/// `Fin n`, a `SafeNat` or `SafeInt`, or the error any other type gives);
/// its default, in the ladder after the field-name rule, is `Nat` (D2013),
/// noted as the literal that made the type `Nat` ([`explain_default`]).
fn queue_number(cx: &mut Ctx, k: &BigUint, expected: &Value) -> Result<Term> {
    let number = Number {
        k: Rc::new(k.clone()),
        expected: expected.clone(),
        span: cx.span,
    };
    // Its error is made only if it is reported ([`Number::stuck_error`]): a
    // list of thousands of numbers queues thousands of these (SW-1048).
    crate::queue::queue_without_error(cx, Rc::new(number), expected.clone(), expected.clone())
}

/// A number literal waiting for its type ([`queue_number`]). Messages show
/// its placeholder as the number (D2091), from [`Check::literal`].
///
/// [`Check::literal`]: crate::queue::Check::literal
struct Number {
    /// Shared by what holds the number: the unifier's table of waiting
    /// literals, the printer's, and the term it is filled with at `Nat`.
    k: Rc<BigUint>,
    expected: Value,
    span: Span,
}

impl crate::queue::Check for Number {
    fn literal(&self) -> Option<Rc<BigUint>> {
        Some(self.k.clone())
    }

    fn stuck_error(&self, _e: &crate::Elaborator, _blocker: Option<usize>) -> Option<Diagnostic> {
        Some(
            Diagnostic::cannot_infer(format!("can't tell what type the number `{}` is", self.k))
                .with_label(self.span, "nothing here says what type it should have"),
        )
    }

    fn resume(&self, cx: &mut Ctx) -> Result<crate::queue::Resumed> {
        let term = check_literal_with(cx, &self.k, false, &self.expected, || self.k.clone())?;
        Ok(crate::queue::Resumed::Done(term))
    }

    fn default_priority(&self) -> Option<crate::queue::Priority> {
        Some(crate::queue::Priority::Nat)
    }

    fn apply_default(&self, cx: &mut Ctx) -> Result<bool> {
        debug_assert!(
            cx.e.attempt.queue.settling(),
            "a number literal was defaulted before the end (invariant 7)"
        );
        let meta = head_meta(cx, &self.expected)?;
        if !cx.unify(&num_type(cx, Kind::Nat)?, &self.expected)? {
            return Ok(false);
        }
        if let Some(meta) = meta {
            cx.e.attempt.defaulted.borrow_mut().push(Defaulted {
                meta,
                span: self.span,
                literal: Some(Written::Whole((*self.k).clone())),
                leaves: Vec::new(),
            });
        }
        Ok(true)
    }
}

/// The bound `n` of `ty` if `ty` is the library's `Fin n`: `Some(Some(n))`
/// when n computes to a number, `Some(None)` when it doesn't (a variable, an
/// unsolved metavariable), and `None` for any other type.
pub(crate) fn fin_bound(g: &Ev, ty: &Value) -> Result<Option<Option<BigUint>>> {
    let Some(fin) = g.env.registry().loaded_data(Builtin::Fin) else {
        return Ok(None);
    };
    match force(g, ty.clone())? {
        Value::Data(d, params) if d == fin && params.len() == 1 => {
            Ok(Some(stitchwort_core::native::as_nat(g, &params[0])?))
        }
        _ => Ok(None),
    }
}

/// The numeral `k` (or `-k`) checked against `expected` if that's `Fin n`
/// (docs/proposals/fin-literals.md): `Fin.ofNatLt n k byComputing` when n is a
/// known number above k, where the kernel confirms `k < n` by computing it.
/// `None` if `expected` isn't a `Fin`.
fn fin_literal(cx: &Ctx, k: &BigUint, negative: bool, expected: &Value) -> Result<Option<Term>> {
    let Some(bound) = fin_bound(&cx.g(), expected)? else {
        return Ok(None);
    };
    let shown = cx.show(expected);
    if negative {
        return Err(cx
            .error(
                "E-FIN-LITERAL",
                format!("a `{shown}` can't be negative"),
                format!("this is negative, but a `{shown}` is expected here"),
            )
            .with_note("a `Fin n` is a number from 0 up to n - 1"));
    }
    let Some(n) = bound else {
        let unsolved = match force(&cx.g(), expected.clone())? {
            Value::Data(_, params) => matches!(
                force(&cx.g(), params[0].clone())?,
                Value::Neutral(Head::Meta(_), _)
            ),
            _ => false,
        };
        let e = cx.error(
            "E-FIN-LITERAL",
            format!("`{k}` can't be checked to be below the bound of `{shown}`"),
            "a numeral can be a `Fin n` only where n is a known number",
        );
        return Err(if unsolved {
            e.with_note(format!(
                "nothing here says what n is yet: write it, as in `({k}: Fin 10)`"
            ))
        } else {
            e.with_note(format!(
                "build it with `Fin.ofNatLt`, giving a proof that `{k}` is below the bound"
            ))
        });
    };
    if *k >= n {
        return Err(cx
            .error(
                "E-FIN-LITERAL",
                format!("{k} isn't below {n}, so it can't be a `{shown}`"),
                if n.bits() == 0 {
                    format!("`{shown}` has no values")
                } else {
                    format!("a `{shown}` is a number from 0 to {}", n.clone() - 1u32)
                },
            )
            .with_note(format!("a `Fin {n}` is a number below {n}")));
    }
    let of_nat_lt = cx
        .g()
        .env
        .registry()
        .loaded_def(Builtin::FinOfNatLt)
        .ok_or_else(|| {
            Diagnostic::unknown_name("a numeral as a `Fin` needs the library's `Fin.ofNatLt`")
                .with_label(cx.span, "here")
        })?;
    let call = Term::app(Term::Def(of_nat_lt), Term::Nat(Rc::new(n)));
    let call = Term::app(call, Term::Nat(Rc::new(k.clone())));
    Ok(Some(Term::app(call, Term::Refl)))
}

/// The bound of the library's `SafeNat` and `SafeInt` (std/Int/Safe.sw):
/// 2^53 - 1, JS's `Number.MAX_SAFE_INTEGER`.
const SAFE_BOUND: u64 = 9_007_199_254_740_991;

/// The numeral `k` (or `-k`) checked against `expected` if that's the
/// library's `SafeNat` or `SafeInt` (SW-354): the record `{ value = k, fits =
/// rfl }`, with `k` as a `Nat` or an `Int`, where the kernel confirms the
/// bound by computing it, as for a `Fin` literal. `None` for any other type.
fn safe_literal(cx: &Ctx, k: &BigUint, negative: bool, expected: &Value) -> Result<Option<Term>> {
    let g = cx.g();
    let Value::Data(d, params) = force(&g, expected.clone())? else {
        return Ok(None);
    };
    if !params.is_empty() {
        return Ok(None);
    }
    let (name, int) = if Some(d) == g.env.registry().loaded_data(Builtin::SafeNat) {
        ("SafeNat", false)
    } else if Some(d) == g.env.registry().loaded_data(Builtin::SafeInt) {
        ("SafeInt", true)
    } else {
        return Ok(None);
    };
    if negative && !int {
        return Err(cx
            .error(
                "E-SAFE-LITERAL",
                "a `SafeNat` can't be negative",
                "this is negative, but a `SafeNat` is expected here",
            )
            .with_note("use a `SafeInt` for numbers that can be negative"));
    }
    if *k > BigUint::from(SAFE_BOUND) {
        let sign = if negative { "-" } else { "" };
        let range = if int {
            format!("a `SafeInt` is a whole number from -{SAFE_BOUND} to {SAFE_BOUND}")
        } else {
            format!("a `SafeNat` is a whole number from 0 to {SAFE_BOUND}")
        };
        return Err(cx
            .error(
                "E-SAFE-LITERAL",
                format!("`{sign}{k}` is out of range for a `{name}`"),
                range,
            )
            .with_note(format!(
                "{SAFE_BOUND} is 2^53 - 1, the largest whole number a JS `number` holds \
                 exactly; use {} for larger numbers",
                if int { "an `Int`" } else { "a `Nat`" }
            )));
    }
    let value = if int {
        int_literal(cx, k, negative)?
    } else {
        Term::Nat(Rc::new(k.clone()))
    };
    Ok(Some(Term::ctor(d, 0, vec![value, Term::Refl])))
}

/// The numeral `k` (or `-k`) checked against `expected` if that's the
/// library's `Rat`: `Rat.ofNat k`, or `Rat.neg (Rat.ofNat k)`, so `algebra`
/// reads it as the ring's number k. `None` for any other type.
fn rat_literal(cx: &Ctx, k: &BigUint, negative: bool, expected: &Value) -> Result<Option<Term>> {
    if !is_rat(cx, expected)? {
        return Ok(None);
    }
    let of_nat = Term::app(
        Term::Def(rat_def(cx, Builtin::RatOfNat)?),
        Term::Nat(Rc::new(k.clone())),
    );
    Ok(Some(if negative {
        Term::app(Term::Def(rat_def(cx, Builtin::RatNeg)?), of_nat)
    } else {
        of_nat
    }))
}

/// Whether `ty` has a `CommutativeRing` instance (a global one, or a
/// dictionary in scope), so a numeral at it is the ring's `ofNat`.
fn is_ring(cx: &mut Ctx, ty: &Value) -> Result<bool> {
    let Some(ring) = crate::interfaces::library_interface(cx.e, "Std.CommutativeRing") else {
        return Ok(false);
    };
    if !operator_interfaces(cx) {
        return Ok(false);
    }
    Ok(crate::interfaces::findable(cx, &Value::Data(ring, vec![ty.clone()].into()))?.is_none())
}

/// The numeral `k` (or `-k`) checked against `expected`, a type other than
/// the built-in number types with a `CommutativeRing` instance
/// (docs/proposals/rat-literals.md §3, D4002): the instance's `ofNat k`, and
/// `-k` its `Neg` negation, as prefix `-` builds. The ring's laws
/// (`ofNatZero`, `ofNatSucc`) make `ofNat k` the number k, `1 + 1 + …`; at
/// `Mod n` that is `k` wrapped, so a `k` at or past the modulus is noted
/// for the `numeral-wraps` lint. `None` for a type with no instance.
fn ring_literal(
    cx: &mut Ctx,
    k: &BigUint,
    negative: bool,
    expected: &Value,
) -> Result<Option<Term>> {
    if !is_ring(cx, expected)? {
        return Ok(None);
    }
    let ring = crate::interfaces::library_interface(cx.e, "Std.CommutativeRing")
        .expect("`is_ring` found it");
    let of_nat = crate::interfaces::method_call(
        cx,
        ring,
        "ofNat",
        expected,
        vec![Term::Nat(Rc::new(k.clone()))],
        None,
    )?;
    if let Some(size) = mod_size(cx, expected)?
        && k >= &size
    {
        let size_rem = k % &size;
        let value = if negative && size_rem.bits() != 0 {
            &size - size_rem
        } else {
            size_rem
        };
        cx.e.note_lint_numeral_wraps(cx.span, value);
    }
    Ok(Some(if negative {
        negation(cx, expected, None, of_nat)?
    } else {
        of_nat
    }))
}

/// `Mod.size n` if `ty` is the library's `Mod n` with `n` a known number:
/// how many values it has, `n`, or 1 for `Mod 0`.
fn mod_size(cx: &Ctx, ty: &Value) -> Result<Option<BigUint>> {
    let g = cx.g();
    let Some((crate::Global::Data(m), _)) = cx.e.scope.get("Std.Mod") else {
        return Ok(None);
    };
    match force(&g, ty.clone())? {
        Value::Data(d, params) if d == m && params.len() == 1 => Ok(
            stitchwort_core::native::as_nat(&g, &params[0])?.map(|n| n.max(BigUint::from(1u32))),
        ),
        _ => Ok(None),
    }
}

/// The largest power of ten a decimal literal at `Rat` may scale by: past
/// it, the number is refused as too large to build rather than computed.
const RAT_EXPONENT_LIMIT: u64 = 100_000;

/// The decimal or exponent literal `text` (or its negation) checked against
/// `expected` if that's the library's `Rat`: exactly the number its digits
/// say, never by way of a double (docs/proposals/rat-literals.md §4). A
/// whole number (`2.0`, `1e3`) is [`rat_literal`]'s term; any other is the
/// reduced record `{ num, den, denPos = rfl, reduced = rfl }`, which the
/// kernel checks by computing, as a `SafeInt` numeral's bound. `None` for
/// any other type.
fn rat_decimal(cx: &Ctx, text: &str, negative: bool, expected: &Value) -> Result<Option<Term>> {
    if !is_rat(cx, expected)? {
        return Ok(None);
    }
    let (mantissa, exponent) = match text.split_once(['e', 'E']) {
        Some((m, e)) => (m, e),
        None => (text, "0"),
    };
    let (whole, fraction) = mantissa.split_once('.').unwrap_or((mantissa, ""));
    let mut num: BigUint = format!("{whole}{fraction}")
        .parse()
        .expect("the lexer only makes digits here");
    // The value is `num * 10^scale`.
    let scale = exponent
        .parse::<i64>()
        .ok()
        .and_then(|e| e.checked_sub(i64::try_from(fraction.len()).ok()?))
        .filter(|s| s.unsigned_abs() <= RAT_EXPONENT_LIMIT);
    let Some(scale) = scale else {
        let sign = if negative { "-" } else { "" };
        return Err(cx
            .error(
                "E-RAT-LITERAL",
                format!("`{sign}{text}` is past the compiler's limit for exact decimals"),
                format!("its exponent, {exponent}, is over {RAT_EXPONENT_LIMIT}"),
            )
            .with_note(format!(
                "a decimal at `Rat` is built exactly while compiling, and one this large would \
                 take too long and too much memory to build; write `({sign}{text}: Float)` if \
                 an approximation is fine"
            )));
    };
    let ten = BigUint::from(10u32);
    if scale >= 0 || num.bits() == 0 {
        let k = num * ten.pow(scale.max(0) as u32);
        return rat_literal(cx, &k, negative, expected);
    }
    // `den` is 10^m = 2^m 5^m, so the common factor is the 2s and 5s
    // they share.
    let m = scale.unsigned_abs();
    let twos = num.trailing_zeros().unwrap_or(m).min(m);
    num >>= twos;
    let five = BigUint::from(5u32);
    let mut fives = 0;
    while fives < m && (&num % &five).bits() == 0 {
        num /= &five;
        fives += 1;
    }
    let den = (BigUint::from(1u32) << (m - twos)) * five.pow((m - fives) as u32);
    if den == BigUint::from(1u32) {
        return rat_literal(cx, &num, negative, expected);
    }
    let rat = cx
        .g()
        .env
        .registry()
        .loaded_data(Builtin::Rat)
        .expect("`is_rat` found it");
    let fields = vec![
        int_literal(cx, &num, negative)?,
        Term::Nat(Rc::new(den)),
        Term::Refl,
        Term::Refl,
    ];
    Ok(Some(Term::ctor(rat, 0, fields)))
}

fn int_literal(cx: &Ctx, k: &BigUint, negative: bool) -> Result<Term> {
    let (int, of_nat) = builtin_ctor(cx, Builtin::OfNat)?;
    let (_, neg_succ) = builtin_ctor(cx, Builtin::NegSucc)?;
    let zero = BigUint::default();
    Ok(if negative && *k != zero {
        let pred = k - 1u32;
        Term::ctor(int, neg_succ, vec![Term::Nat(Rc::new(pred))])
    } else {
        Term::ctor(int, of_nat, vec![Term::Nat(Rc::new(k.clone()))])
    })
}

fn negative_nat() -> Diagnostic {
    Diagnostic::error("E-TYPE-MISMATCH", "a `Nat` can't be negative")
}

/// A literal in a declaration's own type that took its default when the
/// header was finished, as [`explain_header_default`] needs it.
#[derive(Clone)]
pub(crate) struct HeaderLiteral {
    span: Span,
    text: String,
    made: &'static str,
    other: &'static str,
}

/// The header's defaulted literals, read from the attempt that checked it.
pub(crate) fn header_literals(e: &crate::Elaborator) -> Vec<HeaderLiteral> {
    let mut all = Vec::new();
    for x in e.attempt.defaulted.borrow().iter() {
        if let Some(written) = &x.literal {
            let (text, made, other) = match written {
                Written::Whole(k) => (k.to_string(), "Nat", "Int"),
                Written::Decimal(text) => (
                    text.clone(),
                    DECIMAL_DEFAULT.name(),
                    DECIMAL_DEFAULT.other(),
                ),
            };
            all.push(HeaderLiteral {
                span: x.span,
                text,
                made,
                other,
            });
        }
        all.extend(x.leaves.iter().cloned());
    }
    all
}

/// Whether `shown` has `text` as a whole token: not part of a longer
/// number or name.
fn shows_token(shown: &str, text: &str) -> bool {
    let word = |c: char| c.is_alphanumeric() || c == '_' || c == '.';
    shown.match_indices(text).any(|(i, _)| {
        !shown[..i].chars().next_back().is_some_and(word)
            && !shown[i + text.len()..].chars().next().is_some_and(word)
    })
}

/// The types of numbers, which a literal can be at.
const NUMBER_TYPES: [&str; 4] = ["Nat", "Int", "Rat", "Float"];

/// The first pair of parts where two types differ: the same shape is
/// walked together, anything else is a difference.
fn first_parts<'a>(cx: &Ctx, a: &'a Term, b: &'a Term) -> Option<(&'a Term, &'a Term)> {
    let rows = |xs: &'a [Rc<Term>], ys: &'a [Rc<Term>]| {
        xs.iter().zip(ys).find_map(|(x, y)| first_parts(cx, x, y))
    };
    match (a, b) {
        (Term::Data(i, xs), Term::Data(j, ys)) | (Term::Ctor(i, _, xs), Term::Ctor(j, _, ys))
            if i == j && xs.len() == ys.len() =>
        {
            rows(xs, ys)
        }
        (Term::App(f, x, _), Term::App(g, y, _)) => {
            first_parts(cx, f, g).or_else(|| first_parts(cx, x, y))
        }
        (Term::Eq(s, x, y), Term::Eq(t, u, v)) => match (s, t) {
            (Some(s), Some(t)) => first_parts(cx, s, t),
            _ => None,
        }
        .or_else(|| first_parts(cx, x, u))
        .or_else(|| first_parts(cx, y, v)),
        _ => (cx.show_term(a) != cx.show_term(b)).then_some((a, b)),
    }
}

/// Adds a note to a mismatch caused by a literal of the declaration's own
/// type that took its default before the body was checked: the two types
/// first differ in the type that literal is at (`Nat` or `Rat`) against
/// another number type, and the literal is shown in them.
pub(crate) fn explain_header_default(
    cx: &Ctx,
    d: Diagnostic,
    expected: &Value,
    found: &Value,
) -> Diagnostic {
    if d.code != "E-TYPE-MISMATCH" || d.has_header_literal_default_note() {
        return d;
    }
    let literals = cx.e.decl.header_literals.borrow();
    if literals.is_empty() {
        return d;
    }
    let (g, level) = (cx.g(), cx.level());
    let quote = |v: &Value| stitchwort_core::value::quote_shown_within_words(&g, level, v);
    let (Some(e), Some(f)) = (quote(expected), quote(found)) else {
        return d;
    };
    let Some((x, y)) = first_parts(cx, &e, &f) else {
        return d;
    };
    let (x, y) = (cx.show_term(x), cx.show_term(y));
    let shown = [cx.show(expected), cx.show(found)];
    let Some(lit) = literals.iter().find(|l| {
        let other = if x == l.made { &y } else { &x };
        (x == l.made || y == l.made)
            && other.as_str() != l.made
            && NUMBER_TYPES.contains(&other.as_str())
            && shown.iter().any(|s| shows_token(s, &l.text))
    }) else {
        return d;
    };
    let (k, made, other) = (&lit.text, lit.made, lit.other);
    let article = if other == "Int" { "an" } else { "a" };
    d.with_label(lit.span, format!("this literal defaulted to `{made}`"))
        .with_note(format!(
            "this literal in the type defaulted to `{made}` before the body was checked; \
             write `({k}: {other})` in the type if {article} `{other}` was meant"
        ))
        .with_header_literal_default_note()
}

/// Adds the "defaulted literal" explanation to `d` if one of `types` is a
/// metavariable that a literal made `Nat`.
#[inline(never)]
pub(crate) fn explain_default(cx: &Ctx, d: Diagnostic, types: &[&Value]) -> Diagnostic {
    if d.code != "E-TYPE-MISMATCH" || d.has_literal_default_note() {
        return d;
    }
    let defaulted = cx.e.attempt.defaulted.borrow();
    for ty in types {
        let Value::Neutral(Head::Meta(m), _) = ty else {
            continue;
        };
        if let Some((found, written)) = (defaulted.iter())
            .find_map(|x| Some((x, x.literal.as_ref()?)).filter(|(x, _)| x.meta == *m))
        {
            let (k, made, other) = match written {
                Written::Whole(k) => (k.to_string(), "Nat", "Int"),
                Written::Decimal(text) => (
                    text.clone(),
                    DECIMAL_DEFAULT.name(),
                    DECIMAL_DEFAULT.other(),
                ),
            };
            let article = if other == "Int" { "an" } else { "a" };
            return d
                .with_label(found.span, format!("this literal made it a `{made}`"))
                .with_note(format!(
                    "this type became `{made}` because of the literal `{k}`, checked before \
                     anything said otherwise; write `({k}: {other})` if {article} `{other}` \
                     was meant"
                ))
                .with_literal_default_note();
        }
    }
    d
}

// Groups

/// The part of a group above its leaves.
enum Node {
    Leaf(usize),
    Op(BinOp, Box<Node>, Box<Node>, Span),
    Neg(Box<Node>, Span),
}

struct Leaf<'a> {
    expr: &'a Expr,
    /// The operator it's an operand of, for error messages.
    op: &'static str,
    /// A literal `k`, `-k`, `d` or `-d` on its own: it waits until `T` is
    /// decided.
    bare: bool,
    /// An operand of `=` that is a computation: inferred without running it
    /// (D1140 (a), docs/proposals/effect-polymorphism.md).
    passed: bool,
    /// Waits for the other sides ([`Reading::OthersFirst`]).
    aside: bool,
    state: State,
}

#[derive(Clone)]
enum State {
    Waiting,
    Inferred(Term, Value),
    /// Couldn't be inferred: checked against `T` at the end.
    Failed(Diagnostic),
    Done(Term),
}

/// Why a group can't be on a type ([`Group::unsupported`]): the interface
/// with no instance for it, if that is why, and the error's notes.
type Unsupported = (Option<&'static str>, Vec<String>);

#[derive(Default)]
struct Group<'a> {
    leaves: Vec<Leaf<'a>>,
    /// The first prefix `-`, including a negative literal's.
    minus: Option<Span>,
    /// The first decimal or exponent literal on its own: undecided, the
    /// group waits for its type and defaults to the [`DECIMAL_DEFAULT`], and
    /// a prefix `-` doesn't make it an `Int`.
    decimal: Option<usize>,
    /// Whether a leaf's type is an unknown that a waiting decimal will
    /// settle (`let h := 0.5` then `h + h`): the group is taken as having a
    /// decimal ([`Group::has_decimal`]).
    decimal_typed: bool,
    /// Whether it has an arithmetic operator.
    arith: bool,
    /// Whether it's `<` or `<=`.
    ordering: bool,
    /// The first operator in it that only the number types have (`/`, `%`,
    /// a negative literal's `-`): without one, it may be on any type with
    /// the instances its operators need (docs/proposals/interfaces.md
    /// §5.13).
    numeric_only: Option<&'static str>,
    /// Whether it has `%`, the one numbers-only operator `Rat` lacks (its
    /// `/` and negative literals it has).
    rems: bool,
    /// Whether it has a numbers-only operator other than a negative
    /// literal's `-` (`/`, `%`): without one, it may be on a type with a
    /// `CommutativeRing` instance, whose numerals and negation `-5` uses.
    beyond_ring: bool,
    /// Whether it has `+`, binary `-`, a prefix `-` that isn't a literal's,
    /// and `*`.
    adds: bool,
    subs: bool,
    negs: bool,
    muls: bool,
    /// How the sides of an equation are read.
    reading: Reading,
}

/// How the sides of an equation (`=`, `!=`, `==`) that is or has a comparison
/// are read ([`group`]).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
enum Reading {
    /// In order, each on its own until one decides the group's type: a
    /// comparison is a proposition.
    #[default]
    AsWritten,
    /// As written, but a side with a comparison inside that would decide on a
    /// type of propositions (`Some (a < b)` on `Option Prop`), or that is a
    /// pair with one in it, waits until no other side decides (SW-9319).
    OthersFirst,
    /// A side that is a comparison doesn't decide, and is checked against the
    /// type the others decide: a `Bool`, or there is none (SW-944).
    BoolComparisons,
}

/// What decided the group's type, for error messages.
#[derive(Clone, Copy)]
enum Decider {
    Expected,
    Leaf(usize),
    Minus(Span),
    Default,
    /// A `*` or `/` that scales a quantity (`quantity.rs`): this side is a
    /// plain number.
    Scale(Span, &'static str),
}

/// Whether the library's `Add`, `Sub`, `Neg`, `Mul` and `Ord` are declared
/// (after the prelude's bootstrap phase, D187).
fn operator_interfaces(cx: &Ctx) -> bool {
    ["Std.Add", "Std.Sub", "Std.Neg", "Std.Mul", "Std.Ord"]
        .iter()
        .all(|path| crate::interfaces::library_interface(cx.e, path).is_some())
}

pub(crate) fn is_arith(op: BinOp) -> bool {
    matches!(
        op,
        BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod
    )
}

fn is_comparison(op: BinOp) -> bool {
    matches!(
        op,
        BinOp::Eq | BinOp::Ne(_) | BinOp::EqEq | BinOp::Lt | BinOp::Le
    )
}

pub(crate) fn op_text(op: BinOp) -> &'static str {
    match op {
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::Mul => "*",
        BinOp::Div => "/",
        BinOp::Mod => "%",
        BinOp::Eq => "=",
        BinOp::Ne(_) => "!=",
        BinOp::EqEq => "==",
        BinOp::Lt => "<",
        BinOp::Le => "<=",
        BinOp::Append => "++",
        BinOp::Range => "..<",
        BinOp::RangeThrough => "..=",
        BinOp::And => "&&",
        BinOp::Or => "||",
        BinOp::In => "in",
        BinOp::Subset => "⊆",
        BinOp::Union => "∪",
        BinOp::Intersect => "∩",
    }
}

impl<'a> Group<'a> {
    fn tree(&mut self, cx: &Ctx, expr: &'a Expr, op: &'static str) -> Result<Node> {
        cx.g().machine.budget.nesting(PASS)?;
        match expr {
            Expr::Binary(o, a, b, _) if is_arith(*o) => {
                self.arith = true;
                match o {
                    BinOp::Add => self.adds = true,
                    BinOp::Sub => self.subs = true,
                    BinOp::Mul => self.muls = true,
                    BinOp::Mod => {
                        self.rems = true;
                        self.beyond_ring = true;
                        self.numeric_only.get_or_insert("%");
                    }
                    _ => {
                        self.beyond_ring = true;
                        self.numeric_only.get_or_insert(op_text(*o));
                    }
                }
                let a = self.tree(cx, a, op_text(*o))?;
                let b = self.tree(cx, b, op_text(*o))?;
                Ok(Node::Op(*o, Box::new(a), Box::new(b), expr.span()))
            }
            Expr::Neg(inner, span, _) => {
                self.minus.get_or_insert(*span);
                // A literal is a number, so `-5` keeps the group to the
                // number types; `-x` is on any type with a `Neg`.
                if any_literal(expr) {
                    self.numeric_only.get_or_insert("-");
                    return Ok(self.leaf(expr, op));
                }
                self.negs = true;
                Ok(Node::Neg(Box::new(self.tree(cx, inner, "-")?), *span))
            }
            _ => Ok(self.leaf(expr, op)),
        }
    }

    fn leaf(&mut self, expr: &'a Expr, op: &'static str) -> Node {
        if decimal(expr).is_some() && self.decimal.is_none() {
            self.decimal = Some(self.leaves.len());
        }
        self.leaves.push(Leaf {
            expr,
            op,
            bare: any_literal(expr),
            passed: false,
            aside: false,
            state: State::Waiting,
        });
        Node::Leaf(self.leaves.len() - 1)
    }

    /// Whether the group may be on a type other than `Nat` and `Int`: it has
    /// only `+`, `-`, `*`, `<` and `<=` (or is an equation), and the
    /// library's `Add`, `Sub`, `Neg`, `Mul` and `Ord` are declared (after
    /// the prelude's bootstrap phase, D187).
    fn generic(&self, cx: &Ctx) -> bool {
        self.numeric_only.is_none() && operator_interfaces(cx)
    }

    /// The operator an unsupported-type error names: the first that keeps
    /// the group to the number types ([`Group::numeric_only`]), since it is
    /// what refuses the type, or `op`, the operator the error points at.
    fn unsupported_op(&self, op: &'static str) -> &'static str {
        self.numeric_only.unwrap_or(op)
    }

    /// Whether the group may be on `t`: [`Group::generic`]; or `t` is the
    /// library's `Rat`, which has `/` and negative literals too, and the
    /// group has no `%`; or `t` has a `CommutativeRing` instance, which has
    /// negative literals, and the group has no other numbers-only operator.
    fn generic_at(&self, cx: &mut Ctx, t: &Value) -> Result<bool> {
        Ok(self.generic(cx)
            || (!self.rems && operator_interfaces(cx) && is_rat(cx, t)?)
            || (!self.beyond_ring && is_ring(cx, t)?))
    }

    /// Whether a leaf of an undecided group may still make it a `Rat`
    /// ([`Group::generic_at`]): `Rat` is loaded and the group has no `%`.
    fn may_be_rat(&self, cx: &Ctx) -> bool {
        !self.rems && cx.g().env.registry().loaded_data(Builtin::Rat).is_some()
    }

    /// Whether the group, with nothing in it saying its type, is built at
    /// once at an unknown type, its operators' dictionaries left as
    /// obligations. A group with `-` isn't: it waits whole for a type, as
    /// the numbers-only groups do, so an undecided `a - b` stays the `Nat`
    /// or `Int` subtraction it would be without `Sub`. Nor is one with a
    /// decimal: it waits whole too, so that it is built as it would be had
    /// its type been known from the start, and defaults as a decimal does.
    fn built_undecided(&self, cx: &Ctx) -> bool {
        self.generic(cx) && !self.subs && !self.has_decimal()
    }

    /// Whether it has a decimal literal, or a leaf whose type a waiting
    /// decimal will settle.
    fn has_decimal(&self) -> bool {
        self.decimal.is_some() || self.decimal_typed
    }

    /// Notes whether a leaf inferred so far has a type that a waiting
    /// decimal will settle ([`Group::decimal_typed`]).
    fn note_decimal_typed(&mut self, cx: &Ctx) -> Result<()> {
        if self.has_decimal() {
            return Ok(());
        }
        for leaf in &self.leaves {
            if let State::Inferred(_, ty) = &leaf.state
                && let Some(m) = head_meta(cx, ty)?
                && crate::queue::decimal_waits_on(cx, m)?
            {
                self.decimal_typed = true;
                return Ok(());
            }
        }
        Ok(())
    }

    /// Why the group can't be on `t`, a type other than `Nat` and `Int`: an
    /// operator only those have (no interface, no notes), or the interface
    /// its operators need that `t` has no instance of (with notes saying
    /// so). `None` if it can.
    ///
    /// `Neg` is looked for first: a type with one has `Sub` and `Add` too,
    /// its parents, so in a group with a prefix `-` the note names `Neg`.
    fn unsupported(&self, cx: &mut Ctx, t: &Value) -> Result<Option<Unsupported>> {
        if self.rems && is_rat(cx, t)? {
            return Err(rat_remainder(cx));
        }
        if !self.generic_at(cx, t)? {
            return Ok(Some((None, Vec::new())));
        }
        let needed = [
            (self.negs, "Neg", "prefix `-`", "neg"),
            (self.adds, "Add", "`+`", "add"),
            (self.subs, "Sub", "`-`", "sub"),
            (self.muls, "Mul", "`*`", "mul"),
            (self.ordering, "Ord", "`<`", "lessThan"),
        ];
        for (used, name, op, field) in needed {
            let Some(interface) =
                crate::interfaces::library_interface(cx.e, &format!("Std.{name}"))
            else {
                continue;
            };
            if !used {
                continue;
            }
            let goal = Value::Data(interface, vec![t.clone()].into());
            if let Some(why) = crate::interfaces::findable(cx, &goal)? {
                // Its instance failed: the operator waits for it.
                if why.code == "E-FAILED-DEPENDENCY" {
                    return Err(why);
                }
                let mut notes = vec![format!(
                    "on other types {op} is `{name}.{field}`, and there's no `{name}` instance for `{}` here",
                    cx.show(t)
                )];
                if name == "Ord" {
                    notes.extend(crate::interfaces::no_ord_note(cx.e, t));
                }
                let head = match force(&cx.g(), t.clone())? {
                    Value::Data(d, _) => Some(d),
                    _ => None,
                };
                notes.extend(crate::interfaces::failed_signature_notes(
                    cx.e, interface, head,
                ));
                return Ok(Some((Some(name), notes)));
            }
        }
        Ok(None)
    }

    /// Whether leaf `i` waits for the others to decide the group's type: a
    /// comparison side read as a `Bool` ([`Reading::BoolComparisons`]).
    fn waits(&self, i: usize) -> bool {
        self.reading == Reading::BoolComparisons && is_proposition(self.leaves[i].expr)
    }

    /// Whether the group has numeric syntax, so that it defaults to `Nat`.
    fn numeric(&self) -> bool {
        self.arith || self.ordering || self.minus.is_some() || self.leaves.iter().any(|l| l.bare)
    }
}

/// Rebuilds the group `expr` with each leaf replaced by `f` of it, in source
/// order (for computation mode, which runs effectful leaves first).
pub(crate) fn map_leaves(
    cx: &mut Ctx,
    expr: &Expr,
    f: &mut dyn FnMut(&mut Ctx, &Expr) -> Result<Expr>,
) -> Result<Expr> {
    fn tree(
        cx: &mut Ctx,
        expr: &Expr,
        f: &mut dyn FnMut(&mut Ctx, &Expr) -> Result<Expr>,
    ) -> Result<Expr> {
        cx.g().machine.budget.nesting(PASS)?;
        match expr {
            Expr::Binary(op, a, b, at) if is_arith(*op) => {
                let a = tree(cx, a, f)?;
                let b = tree(cx, b, f)?;
                Ok(Expr::Binary(*op, Box::new(a), Box::new(b), *at))
            }
            Expr::Neg(inner, span, form) if !any_literal(expr) => {
                Ok(Expr::Neg(Box::new(tree(cx, inner, f)?), *span, *form))
            }
            _ => f(cx, expr),
        }
    }
    match expr {
        Expr::Binary(op, a, b, at) if is_comparison(*op) => {
            let a = tree(cx, a, f)?;
            let b = tree(cx, b, f)?;
            Ok(Expr::Binary(*op, Box::new(a), Box::new(b), *at))
        }
        _ => tree(cx, expr, f),
    }
}

/// Elaborates the group `expr` (arithmetic, a comparison, or a prefix `-`
/// that isn't part of a negative literal), against `expected` if
/// it's an arithmetic tree and that's given: its term and type.
pub(crate) fn group(cx: &mut Ctx, expr: &Expr, expected: Option<&Value>) -> Result<(Term, Value)> {
    // An equation with a comparison as a side: the comparison is a
    // proposition, so the equation is between propositions. If that fails
    // (the other side is a `Bool`, as in `(m < k) = (m < k && b)`), with
    // everything it did undone, the comparison sides are read as `Bool`s,
    // as if written `((m < k): Bool)` (SW-944). If that fails too, the
    // first error is reported, unless nothing decides a comparison.
    //
    // A comparison inside a side (`Some (m < k) = Some b`) waits for the
    // other side from the start (SW-9319), and the equation is read as
    // written if that fails.
    let Expr::Binary(BinOp::Eq | BinOp::Ne(_) | BinOp::EqEq, a, b, _) = expr else {
        return group_literals(cx, expr, expected, Reading::AsWritten, &Cell::new(false));
    };
    let as_sides = comparison_side(a) || comparison_side(b);
    if !(as_sides || has_comparison(a) || has_comparison(b)) || cx.e.decl.late_literals.get() != 0 {
        return group_literals(cx, expr, expected, Reading::AsWritten, &Cell::new(false));
    }
    let set_aside = Cell::new(false);
    let mut snapshot = crate::undo::Snapshot::take(cx);
    let mut first = match group_literals(cx, expr, expected, Reading::OthersFirst, &set_aside) {
        Err(e) if !crate::undo::fatal(&e) && !snapshot.drafted_since(cx) => e,
        done => return done,
    };
    if set_aside.get() {
        snapshot.restore(cx);
        snapshot = crate::undo::Snapshot::take(cx);
        first = match group_literals(cx, expr, expected, Reading::AsWritten, &set_aside) {
            Err(e) if !crate::undo::fatal(&e) && !snapshot.drafted_since(cx) => e,
            done => return crate::retries::ran_out_after(&first, done),
        };
    }
    if !as_sides {
        return Err(first);
    }
    let said = snapshot.restore_saying(cx);
    let again = crate::undo::Snapshot::take(cx);
    match group_literals(cx, expr, expected, Reading::BoolComparisons, &set_aside) {
        Err(e) if !crate::undo::fatal(&e) => {
            // That nothing decides a side is why it can't be a `Bool`.
            let undecided = e.kind == ErrorKind::NoInstance;
            let second = again.restore_saying(cx).with(e);
            if undecided {
                return Err(second);
            }
            Err(said.again_after(cx, first, &second))
        }
        done => crate::retries::ran_out_after(&first, done),
    }
}

/// Whether `expr` is a comparison that is a proposition: `a = b`, `a != b`,
/// `a < b`, `a <= b` (`>` and `>=` are written with them), `x ∈ c` or `a ⊆ b`.
fn is_proposition(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Binary(
            BinOp::Eq | BinOp::Ne(_) | BinOp::Lt | BinOp::Le | BinOp::In | BinOp::Subset,
            ..
        )
    )
}

/// Whether `expr`, a side of an equation, is a comparison to read again as a
/// `Bool`. Not one with such a side itself, which has been read twice already:
/// each level of `((a = b) = c) = d` would double the work.
fn comparison_side(expr: &Expr) -> bool {
    match expr {
        Expr::Binary(_, a, b, _) => {
            is_proposition(expr) && !is_proposition(a) && !is_proposition(b)
        }
        _ => false,
    }
}

/// Whether `expr` isn't a comparison but has one inside.
fn has_comparison(expr: &Expr) -> bool {
    !is_proposition(expr) && contains(expr, is_proposition)
}

fn group_literals(
    cx: &mut Ctx,
    expr: &Expr,
    expected: Option<&Value>,
    reading: Reading,
    set_aside: &Cell<bool>,
) -> Result<(Term, Value)> {
    let group_in = |cx: &mut Ctx, expr: &Expr, expected: Option<&Value>| {
        group_with(cx, expr, expected, reading, set_aside)
    };
    if !matches!(expr, Expr::Neg(_, _, NegForm::Argument)) {
        return group_in(cx, expr, expected);
    }
    crate::queue::framed(
        cx,
        |cx| group_in(cx, expr, expected),
        |_| NegatedFrame { expr: expr.clone() },
    )
}

/// An unbracketed negative argument, as an error frame (D2091):
/// [`function_operand_note`], also for a check inside it that waits and
/// fails later.
struct NegatedFrame {
    expr: Expr,
}

impl crate::queue::ErrorFrame for NegatedFrame {
    fn map(&self, cx: &mut Ctx, e: Diagnostic) -> Diagnostic {
        function_operand_note(cx, &self.expr, e)
    }
}

/// `f -g x` is `f (-g) x`: when `g` is a function, the mismatch on it is
/// explained (docs/proposals/negative-arguments.md §4.2, D1467).
#[inline(never)]
fn function_operand_note(cx: &mut Ctx, expr: &Expr, e: Diagnostic) -> Diagnostic {
    let Expr::Neg(inner, _, NegForm::Argument) = expr else {
        return e;
    };
    if e.code != "E-TYPE-MISMATCH" || any_literal(inner) {
        return e;
    }
    let name = match &**inner {
        Expr::Var(name) => name.text.clone(),
        Expr::Field(..) => "this".into(),
        _ => return e,
    };
    let is_function = matches!(
        attempt(cx, |cx| infer(cx, inner)),
        Ok(Some((_, ty))) if matches!(force(&cx.g(), ty.clone()), Ok(Value::Pi(..)))
    );
    if !is_function {
        return e;
    }
    e.with_note(format!(
        "`-{name}` negates `{name}` alone here, not a call of it (a `-` right before an argument \
         negates just that argument); to negate a call such as `g x`, write `(-(g x))`"
    ))
}

/// The number of terms in a left-nested chain of one of `+`, `-` or `*`, and
/// the operator, or `None` if `expr` isn't one.
fn left_chain(expr: &Expr) -> Option<(BinOp, usize)> {
    let Expr::Binary(op @ (BinOp::Add | BinOp::Sub | BinOp::Mul), _, _, _) = expr else {
        return None;
    };
    let op = *op;
    let mut terms = 1;
    let mut cur = expr;
    while let Expr::Binary(o, left, _, _) = cur {
        if *o != op {
            return None;
        }
        terms += 1;
        cur = left.as_ref();
    }
    Some((op, terms))
}

/// A note about a long left-nested chain of `+`, `-` or `*` (D2844), or
/// `None` if `expr` isn't one or isn't long.
fn chain_note(expr: &Expr) -> Option<String> {
    let (op, terms) = left_chain(expr)?;
    if terms <= 1_000 {
        return None;
    }
    let terms = with_commas(terms as u64);
    Some(match op {
        BinOp::Add => format!("this sum has {terms} terms; write long sums as a list, `[…].sum`"),
        BinOp::Mul => {
            format!("this product has {terms} terms; write long products as a list, `[…].product`")
        }
        _ => format!("this chain has {terms} terms; split it with `let`"),
    })
}

/// Whether `e` already carries a note from [`chain_note`].
fn has_chain_note(e: &Diagnostic) -> bool {
    e.notes.iter().any(|n| {
        n.starts_with("this sum has ")
            || n.starts_with("this product has ")
            || n.starts_with("this chain has ")
    })
}

/// Adds the note from [`chain_note`] when `e` ran out of stack on `expr`.
/// An error that passes back up through nested chains keeps one note.
pub(crate) fn long_chain_note(expr: &Expr, e: Diagnostic) -> Diagnostic {
    if !e.is_resource() || has_chain_note(&e) {
        return e;
    }
    match chain_note(expr) {
        Some(note) => e.with_note(note),
        None => e,
    }
}

/// The two sides of a comparison, or the one tree of an arithmetic group.
type Sides = (Node, Option<Node>);

/// The group `expr` taken apart into its leaves, none elaborated yet: the
/// group, its comparison if it is one, and its sides.
fn prepare<'a>(
    cx: &mut Ctx,
    expr: &'a Expr,
    reading: Reading,
) -> Result<(Group<'a>, Option<BinOp>, Sides)> {
    let mut g = Group {
        reading,
        ..Group::default()
    };
    let (top, sides) = match expr {
        Expr::Binary(op, a, b, _) if is_comparison(*op) => {
            g.ordering = matches!(op, BinOp::Lt | BinOp::Le);
            let a = g
                .tree(cx, a, op_text(*op))
                .map_err(|e| long_chain_note(a, e))?;
            let b = g
                .tree(cx, b, op_text(*op))
                .map_err(|e| long_chain_note(b, e))?;
            if *op == BinOp::Eq {
                for side in [&a, &b] {
                    if let Node::Leaf(i) = side
                        && crate::effects::passed_operand(cx, g.leaves[*i].expr)?
                    {
                        g.leaves[*i].passed = true;
                    }
                }
            }
            (Some(*op), (a, Some(b)))
        }
        _ => (
            None,
            (
                g.tree(cx, expr, "").map_err(|e| long_chain_note(expr, e))?,
                None,
            ),
        ),
    };
    Ok((g, top, sides))
}

/// A comparison with a `_` for a side where a function is expected, in which
/// `_` may have been meant for its argument (`xs.any (_ == path)`): `e`, its
/// type mismatch, with the section that says it.
pub(crate) fn hole_compared_note(expr: &Expr, e: Diagnostic) -> Diagnostic {
    let Expr::Binary(op, a, b, _) = expr else {
        return e;
    };
    // An error inside a side is about that, not about the comparison.
    if e.is_resource() || e.primary_span() != Some(expr.span()) {
        return e;
    }
    let op = op_text(*op);
    let (section, body) = match (&**a, &**b) {
        (Expr::Hole(_), Expr::Hole(_)) => return e,
        (Expr::Hole(_), other) => {
            let other = crate::queue::syntax(other);
            (format!("({op} {other})"), format!("x {op} {other}"))
        }
        (other, Expr::Hole(_)) => {
            let other = crate::queue::syntax(other);
            (format!("({other} {op})"), format!("{other} {op} x"))
        }
        _ => return e,
    };
    e.with_note(format!(
        "a `_` stands for a value that the compiler is to work out, not for a function's \
         argument: leave it out, `{section}`, or name the argument, `x => {body}`"
    ))
}

/// For `_ + 1` where a function is expected, as if `_` were its parameter.
const HOLE_AS_PARAMETER: &str = "a `_` stands for a value that the compiler is to work out, not \
                                 for a function's argument: name the argument, as in `n => n + 1`";

/// What the group is called in messages.
fn what(top: Option<BinOp>) -> &'static str {
    if top.is_some() {
        "comparison"
    } else {
        "arithmetic"
    }
}

fn group_with(
    cx: &mut Ctx,
    expr: &Expr,
    expected: Option<&Value>,
    reading: Reading,
    set_aside: &Cell<bool>,
) -> Result<(Term, Value)> {
    let (mut g, top, sides) = prepare(cx, expr, reading)?;
    // Comparisons constrain their operands, not their result.
    let expected = if top.is_some() { None } else { expected };
    let what = what(top);
    // An equation with no arithmetic in it may be on any type.
    let equality = matches!(top, Some(BinOp::Eq | BinOp::Ne(_) | BinOp::EqEq))
        && !g.arith
        && g.minus.is_none();
    let mut decided: Option<(Value, Decider)> = None;
    // Whether it may be arithmetic on a quantity (`quantity.rs`).
    let quantities = g.arith || g.minus.is_some();

    // 1. The expected type.
    if let Some(e) = expected {
        match classify(cx, e)? {
            Class::Num(kind) => decided = Some((num_type(cx, kind)?, Decider::Expected)),
            Class::Unknown => {}
            Class::Other if quantities && let Some(q) = quantity::quantity_of(cx, e)? => {
                return quantity::group(
                    cx,
                    expr,
                    &mut g,
                    top,
                    sides,
                    expected,
                    &q,
                    Decider::Expected,
                    None,
                );
            }
            Class::Other => match g.unsupported(cx, e)? {
                None => decided = Some((e.clone(), Decider::Expected)),
                Some((missing, notes)) => {
                    let op = match &sides.0 {
                        Node::Op(op, ..) => op_text(*op),
                        _ => "-",
                    };
                    let title = if missing == Some("Neg") {
                        neg_title()
                    } else {
                        operator_title(g.unsupported_op(op))
                    };
                    let error = cx.error(
                        "E-TYPE-MISMATCH",
                        title,
                        format!("but `{}` is expected here", cx.show(e)),
                    );
                    let hole = g
                        .leaves
                        .iter()
                        .any(|leaf| matches!(leaf.expr, Expr::Hole(_)));
                    let notes = match hole && matches!(force(&cx.g(), e.clone())?, Value::Pi(..)) {
                        true => vec![HOLE_AS_PARAMETER.to_string()],
                        false => notes,
                    };
                    return Err(notes.into_iter().fold(error, Diagnostic::with_note));
                }
            },
        }
    }

    // 2. Pass 1: leaves that can't default anything. With a prefix `-` in
    // the group, only an `Int` or a `Float` leaf decides here, or one of
    // another type with a `Neg` instance (docs/proposals/subtraction.md
    // §3.2): any other number or unknown leaf is left inferred, and the `-`
    // below makes the group `Int`, so the leaf's mismatch is reported
    // against the `-` (as when the `-` came first).
    for i in 0..g.leaves.len() {
        if decided.is_some() {
            break;
        }
        let expr = g.leaves[i].expr;
        if !matches!(expr, Expr::Ann(..)) && (has_number(expr) || hopeless(expr)) {
            continue;
        }
        if g.minus.is_some() {
            if let Some((term, ty)) = probe_leaf(cx, &mut g, i)? {
                match classify(cx, &ty)? {
                    Class::Num(kind @ (Kind::Int | Kind::Float)) => {
                        decided = Some((num_type(cx, kind)?, Decider::Leaf(i)));
                    }
                    // A quantity has its own arithmetic, taken up below; in
                    // a group with a negative literal only a number will do.
                    Class::Other
                        if g.generic_at(cx, &ty)? && quantity::quantity_of(cx, &ty)?.is_none() =>
                    {
                        match g.unsupported(cx, &ty)? {
                            None => decided = Some((ty.clone(), Decider::Leaf(i))),
                            Some(why) => return Err(unsupported_leaf(cx, &g, i, &ty, why)),
                        }
                    }
                    _ => {}
                }
                g.leaves[i].state = State::Inferred(term, ty);
            }
            continue;
        }
        if !g.waits(i) {
            decided = infer_or_set_aside(cx, &mut g, i, equality, set_aside)?;
        }
    }
    if quantities && let Some((q, i)) = inferred_quantity(cx, &g)? {
        return quantity::group(
            cx,
            expr,
            &mut g,
            top,
            sides,
            expected,
            &q,
            Decider::Leaf(i),
            None,
        );
    }

    // 3. Minus signs: an otherwise undecided group is an `Int`, unless a
    // leaf with a literal inside it, which pass 1 left, says otherwise, or
    // it has a decimal, which can't be an `Int`: that group waits.
    if g.minus.is_some() && decided.is_none() {
        decided = minus_leaf_decides(cx, &mut g)?;
    }
    if g.minus.is_some() && decided.is_none() {
        g.note_decimal_typed(cx)?;
    }
    if let Some(span) = g.minus {
        match &decided {
            None if g.has_decimal() => {}
            None => decided = Some((num_type(cx, Kind::Int)?, Decider::Minus(span))),
            Some((t, _)) if matches!(classify(cx, t)?, Class::Num(Kind::Nat)) => {
                return Err(negative_nat()
                    .with_label(
                        span,
                        "this `-` needs an `Int`, but a `Nat` is expected here",
                    )
                    .with_generic_note("use an `Int` for numbers that can be negative"));
            }
            Some(_) => {}
        }
    }

    // 4. Pass 2: the rest, except bare literals. One that waits for the others
    // ([`Reading::OthersFirst`]) is left for a second round.
    let count = g.leaves.len();
    for (last, i) in (0..count)
        .map(|i| (false, i))
        .chain((0..count).map(|i| (true, i)))
    {
        if g.leaves[i].bare || !matches!(g.leaves[i].state, State::Waiting) {
            continue;
        }
        match &decided {
            Some((t, decider)) if quantities && matches!(classify(cx, t)?, Class::Num(_)) => {
                let (t, decider) = (t.clone(), *decider);
                // A leaf that isn't the number this is on may be a quantity
                // it scales or divides (`k * a`, `let n: Nat := a / b`).
                let snapshot = crate::undo::Snapshot::take(cx);
                let e = match check_leaf(cx, &g, i, &t, decider, what) {
                    Ok(term) => {
                        g.leaves[i].state = State::Done(term);
                        continue;
                    }
                    Err(e)
                        if e.code == "E-TYPE-MISMATCH"
                            && !crate::undo::fatal(&e)
                            && !snapshot.drafted_since(cx) =>
                    {
                        e
                    }
                    Err(e) => return Err(e),
                };
                snapshot.restore(cx);
                if let Ok((term, ty)) = speculate(cx, g.leaves[i].expr, g.leaves[i].passed)?
                    && let Some(q) = quantity::quantity_of(cx, &ty)?
                {
                    g.leaves[i].state = State::Inferred(term, ty);
                    let decider = Decider::Leaf(i);
                    return quantity::group(
                        cx,
                        expr,
                        &mut g,
                        top,
                        sides,
                        expected,
                        &q,
                        decider,
                        Some(&t),
                    );
                }
                return Err(e);
            }
            Some((t, decider)) => {
                let (t, decider) = (t.clone(), *decider);
                let term = check_leaf(cx, &g, i, &t, decider, what)?;
                g.leaves[i].state = State::Done(term);
            }
            None if g.waits(i) || (g.leaves[i].aside && !last) => {}
            None => {
                decided = match last {
                    true => infer_leaf(cx, &mut g, i, equality)?,
                    false => infer_or_set_aside(cx, &mut g, i, equality, set_aside)?,
                };
                if quantities && let Some((q, i)) = inferred_quantity(cx, &g)? {
                    let decider = Decider::Leaf(i);
                    return quantity::group(
                        cx, expr, &mut g, top, sides, expected, &q, decider, None,
                    );
                }
            }
        }
    }

    // 5. Defaulting.
    if decided.is_none() {
        for (i, leaf) in g.leaves.iter().enumerate() {
            if let State::Inferred(_, ty) = &leaf.state
                && let Class::Num(kind) = classify(cx, ty)?
            {
                decided = Some((num_type(cx, kind)?, Decider::Leaf(i)));
                break;
            }
        }
    }
    if decided.is_none() {
        if g.numeric() {
            // Nothing in it says its type (K4). With only `+`, `*`, `<`,
            // `<=` and equations, which any type with the instances has, it
            // is built now at an unknown type: its bare literals wait for
            // it (`queue_number`), its operators' dictionaries are
            // obligations on it, and its shape (`a = b`, `a < b`) is known
            // at once, as Lean elaborates `@Eq ?α 0 0`. `Nat` is the
            // literals' default, in the ladder (D2013); the operators are
            // then specialised at the end (§5.10). With `/`, `%` or a
            // prefix `-`, only a number type will do, and the group waits
            // whole; so does one with a binary `-` or a decimal
            // ([`Group::built_undecided`]).
            g.note_decimal_typed(cx)?;
            if !g.built_undecided(cx) {
                return queue_group(cx, expr, g, top, expected);
            }
            let t = match expected {
                Some(e) => e.clone(),
                None => {
                    let meta = cx.fresh_meta();
                    cx.eval(&meta)?
                }
            };
            for (i, leaf) in g.leaves.iter().enumerate() {
                if let State::Inferred(_, ty) = &leaf.state
                    && !unify_leaf(cx, ty, &t)?
                {
                    return Err(mixed(cx, &g, i, ty, &t, Decider::Default, what));
                }
            }
            // Its type defaults to `Nat` where nothing else says, as its
            // literals' would, also when it has none (`_ ≤ _`, `a < b` with
            // `a` and `b` of unknown type): a default of the type alone.
            if let Some(m) = head_meta(cx, &t)? {
                let error = cx
                    .error(
                        "E-CANNOT-INFER",
                        format!("can't tell what type this {what} is on"),
                        "nothing here says what type its numbers are",
                    )
                    .with_kind(ErrorKind::CannotInfer);
                let check = GroupType {
                    t: t.clone(),
                    span: expr.span(),
                    leaves: leaf_literals(expr, "Nat", "Int"),
                };
                crate::queue::queue_constraint(cx, Rc::new(check), m, error)?;
            }
            decided = Some((t, Decider::Default));
        } else {
            // An equality with nothing numeric about it: the first leaf's
            // type, as before groups.
            for (i, leaf) in g.leaves.iter().enumerate() {
                if let State::Inferred(_, ty) = &leaf.state {
                    decided = Some((ty.clone(), Decider::Leaf(i)));
                    break;
                }
            }
        }
    }
    let Some((t, decider)) = decided else {
        if g.reading == Reading::BoolComparisons {
            return Err(Diagnostic::error(
                "E-TYPE-MISMATCH",
                "no side of the equation decides its type",
            ));
        }
        // Nothing could be inferred.
        let failed = g.leaves.into_iter().rev().find_map(|l| match l.state {
            State::Failed(e) => Some(e),
            _ => None,
        });
        return Err(failed.expect("a group with no type has a leaf that failed"));
    };
    finish(cx, expr, g, top, sides, expected, &t, decider)
}

/// The first leaf inferred so far whose type is a quantity
/// (`quantity.rs`), and which it is.
fn inferred_quantity(cx: &Ctx, g: &Group) -> Result<Option<(quantity::Quantity, usize)>> {
    for (i, leaf) in g.leaves.iter().enumerate() {
        if let State::Inferred(_, ty) = &leaf.state
            && let Some(q) = quantity::quantity_of(cx, ty)?
        {
            return Ok(Some((q, i)));
        }
    }
    Ok(None)
}

/// A leaf's inferred type `ty` against the group's type `t`: they unify, or
/// the comparison waits for an unknown the postponement queue will settle
/// (a leaf `f x` whose function's result type is a waiting dot call's, as
/// in `let f := (s) => s.size`, `f (Circle 4) == 4`).
fn unify_leaf(cx: &mut Ctx, ty: &Value, t: &Value) -> Result<bool> {
    Ok(cx.unify(ty, t)?
        || crate::queue::compare_waiting(cx, ty, t, crate::queue::Failure::Mismatch)?)
}

/// Steps 6 and 7 of a group whose type `t` is decided: its leaves finished
/// at `t`, and its term built.
#[expect(
    clippy::too_many_arguments,
    reason = "the group's parts, as `group_in` has them"
)]
fn finish(
    cx: &mut Ctx,
    expr: &Expr,
    mut g: Group,
    top: Option<BinOp>,
    sides: Sides,
    expected: Option<&Value>,
    t: &Value,
    decider: Decider,
) -> Result<(Term, Value)> {
    let what = what(top);
    // 6. Finish the leaves.
    for i in 0..g.leaves.len() {
        let state = std::mem::replace(&mut g.leaves[i].state, State::Waiting);
        let term = match state {
            State::Done(term) => term,
            State::Inferred(term, ty) => {
                if !unify_leaf(cx, &ty, t)? {
                    return Err(mixed(cx, &g, i, &ty, t, decider, what));
                }
                term
            }
            State::Waiting | State::Failed(_) => check_leaf(cx, &g, i, t, decider, what)?,
        };
        g.leaves[i].state = State::Done(term);
    }

    // 7. Build.
    let kind = match classify(cx, t)? {
        Class::Num(kind) => Some(kind),
        _ => None,
    };
    let mut leaves: Vec<Option<Term>> = g
        .leaves
        .into_iter()
        .map(|l| match l.state {
            State::Done(term) => Some(term),
            _ => unreachable!("every leaf is finished"),
        })
        .collect();
    let a = build(cx, sides.0, t, kind, &mut leaves)?;
    let Some(op) = top else {
        if let Some(e) = expected
            && !cx.unify(t, e)?
        {
            return Err(cx.mismatch(e, t));
        }
        return Ok((a, t.clone()));
    };
    let b = build(
        cx,
        sides.1.expect("a comparison has two sides"),
        t,
        kind,
        &mut leaves,
    )?;
    crate::probe::record_sides(cx, expr, op, &a, &b);
    let prop = Value::Sort(Sort::Prop);
    let (term, ty) = match op {
        BinOp::Lt | BinOp::Le => (operator(cx, op, t, kind, a, b)?, prop),
        _ => equation(cx, op, a, b, t)?,
    };
    if let (Term::Def(id), _) = term.spine() {
        cx.e.note_operator(expr.span(), *id);
    }
    Ok((term, ty))
}

/// K4 for a group (docs/proposals/postponement.md §5.4): a group that
/// nothing decides (no expected type, no leaf of a known type, no `-`, no
/// decimal) waits for its type instead of becoming `Nat` at once. The type
/// is the expected type, an unknown, for arithmetic, or a fresh unknown.
/// Every leaf inferred so far has an unknown type, and each is made that
/// type now, so that whatever fixes one of them later fixes the group. The
/// leaves inferred are kept as terms: their unknowns were made inside the
/// group, so undoing them would lose what fixes it (as for a `.field`'s
/// receiver, invariant 6). The bare literals and the leaves that failed are
/// still syntax. Resumed, the group is finished at its type as if that had
/// decided it from the start; its default, in the ladder after the
/// field-name rule, is `Nat` (D2013), or the [`DECIMAL_DEFAULT`] for a group
/// with a decimal, tried before `Nat`'s.
fn queue_group(
    cx: &mut Ctx,
    expr: &Expr,
    g: Group,
    top: Option<BinOp>,
    expected: Option<&Value>,
) -> Result<(Term, Value)> {
    let t = match expected {
        Some(e) => e.clone(),
        None => {
            let meta = cx.fresh_meta();
            cx.eval(&meta)?
        }
    };
    for (i, leaf) in g.leaves.iter().enumerate() {
        if let State::Inferred(_, ty) = &leaf.state
            && !unify_leaf(cx, ty, &t)?
        {
            return Err(mixed(cx, &g, i, ty, &t, Decider::Default, what(top)));
        }
    }
    let ty = match top {
        None => t.clone(),
        Some(BinOp::EqEq) => Value::Data(builtin_data(cx, Builtin::Bool)?, Vec::new().into()),
        Some(_) => Value::Sort(Sort::Prop),
    };
    let error = cx
        .error(
            "E-CANNOT-INFER",
            format!("can't tell what type this {} is on", what(top)),
            "nothing here says what type its numbers are",
        )
        .with_kind(ErrorKind::CannotInfer);
    let item = NumberGroup {
        expr: expr.clone(),
        decimal: g.has_decimal(),
        reading: g.reading,
        states: g.leaves.into_iter().map(|l| l.state).collect(),
        expected: expected.cloned(),
        t: t.clone(),
    };
    let placeholder = crate::queue::queue(cx, Rc::new(item), t, ty.clone(), error)?;
    Ok((placeholder, ty))
}

/// A group waiting for its type (K4, [`queue_group`]): its syntax, what
/// each leaf had come to, and its type.
struct NumberGroup {
    expr: Expr,
    /// Whether it has a decimal literal, which sets its default.
    decimal: bool,
    /// As the group was read.
    reading: Reading,
    states: Vec<State>,
    expected: Option<Value>,
    t: Value,
}

impl crate::queue::Check for NumberGroup {
    fn display(&self, _cx: &Ctx) -> Option<String> {
        // The group as written (D2091).
        Some(crate::queue::syntax(&self.expr))
    }

    fn resume(&self, cx: &mut Ctx) -> Result<crate::queue::Resumed> {
        let (mut g, top, sides) = prepare(cx, &self.expr, self.reading)?;
        for (leaf, state) in g.leaves.iter_mut().zip(&self.states) {
            leaf.state = state.clone();
        }
        let t = force(&cx.g(), self.t.clone())?;
        let defaulted = (cx.e.attempt.defaulted.borrow().iter())
            .any(|d| d.literal.is_none() && d.span == self.expr.span());
        // What a message says decided it: the ladder's default; the
        // expected type; or the first leaf whose type is now known.
        let decider = if defaulted {
            Decider::Default
        } else if self.expected.is_some() {
            Decider::Expected
        } else {
            let mut leaf = Decider::Default;
            for (i, l) in g.leaves.iter().enumerate() {
                if let State::Inferred(_, ty) = &l.state
                    && !matches!(classify(cx, ty)?, Class::Unknown)
                {
                    leaf = Decider::Leaf(i);
                    break;
                }
            }
            leaf
        };
        // An operator doesn't steer the default: `%` beside a decimal that
        // nothing gave a type is `Rat`'s missing `%`, not a `Float`
        // (docs/proposals/rat-default-decimals.md §4.2).
        if defaulted && g.rems && is_rat(cx, &t)? {
            let mut error = rat_remainder(cx);
            if let Some(i) = g.decimal {
                let k = crate::queue::syntax(g.leaves[i].expr);
                error = error.with_note(format!(
                    "a decimal is a `Rat` when nothing says its type; write `({k}: Float)` if a \
                     `Float` was meant"
                ));
            }
            return Err(error);
        }
        // A type other than `Nat`, `Int` and `Float` must have what the
        // operators need, as when it is expected from the start (step 1).
        let equality = matches!(top, Some(BinOp::Eq | BinOp::Ne(_) | BinOp::EqEq)) && !g.arith;
        if (g.arith || g.minus.is_some())
            && let Some(q) = quantity::quantity_of(cx, &t)?
        {
            let expected = if top.is_none() { Some(&t) } else { None };
            let (term, _) = quantity::group(
                cx, &self.expr, &mut g, top, sides, expected, &q, decider, None,
            )?;
            return Ok(crate::queue::Resumed::Done(term));
        }
        if !equality
            && matches!(classify(cx, &t)?, Class::Other)
            && let Some((missing, notes)) = g.unsupported(cx, &t)?
        {
            let op = match &sides.0 {
                Node::Op(op, ..) => op_text(*op),
                _ => top.map_or("-", op_text),
            };
            let title = if missing == Some("Neg") {
                neg_title()
            } else {
                operator_title(g.unsupported_op(op))
            };
            let error = cx.error(
                "E-TYPE-MISMATCH",
                title,
                format!("but this is on `{}`", cx.show(&t)),
            );
            let error = crate::effects::marked_unrun(cx, &t, error);
            return Err(notes.into_iter().fold(error, Diagnostic::with_note));
        }
        let (term, _) = finish(
            cx,
            &self.expr,
            g,
            top,
            sides,
            self.expected.as_ref(),
            &t,
            decider,
        )?;
        Built { term }.resume(cx)
    }

    fn default_priority(&self) -> Option<crate::queue::Priority> {
        Some(if self.decimal {
            crate::queue::Priority::Decimal
        } else {
            crate::queue::Priority::Nat
        })
    }

    fn apply_default(&self, cx: &mut Ctx) -> Result<bool> {
        debug_assert!(
            cx.e.attempt.queue.settling(),
            "a number group was defaulted before the end (invariant 7)"
        );
        let meta = head_meta(cx, &self.t)?;
        let default = if self.decimal {
            decimal_default(cx)?
        } else {
            num_type(cx, Kind::Nat)?
        };
        if !cx.unify(&default, &self.t)? {
            return Ok(false);
        }
        if !self.decimal {
            cx.e.note_lint_nat_defaulted_group(self.expr.span());
        }
        if let Some(meta) = meta {
            cx.e.attempt.defaulted.borrow_mut().push(Defaulted {
                meta,
                span: self.expr.span(),
                literal: None,
                leaves: if self.decimal {
                    leaf_literals(&self.expr, DECIMAL_DEFAULT.name(), DECIMAL_DEFAULT.other())
                } else {
                    leaf_literals(&self.expr, "Nat", "Int")
                },
            });
        }
        Ok(true)
    }
}

/// A [`NumberGroup`] that is built, and waits again for an operand whose
/// number isn't known yet ([`multiple_waits`]).
struct Built {
    term: Term,
}

impl crate::queue::Check for Built {
    fn resume(&self, cx: &mut Ctx) -> Result<crate::queue::Resumed> {
        Ok(match multiple_waits(cx, &self.term)? {
            Some(blocker) => crate::queue::Resumed::WaitingAs(
                crate::queue::on(blocker),
                Rc::new(Built {
                    term: self.term.clone(),
                }),
            ),
            None => crate::queue::Resumed::Done(self.term.clone()),
        })
    }
}

/// The least `k` for which `k * x` isn't computed while `x` is unknown.
const LARGE_MULTIPLE: u32 = 1 << 12;

/// The unfilled placeholder in the second factor of a product in `term` whose
/// first is a number of [`LARGE_MULTIPLE`] or more, if there is one. `k * x`
/// is defined by taking 1 from `k` at a time, so with `x` unknown its value
/// takes `k` steps and ends in a chain of `k` sums: `(2.pow 64 - 1) * (2.pow
/// 64 - 1)` where only the first `2.pow 64` is known yet has none. Once `x` is
/// a number, it is one multiplication.
fn multiple_waits(cx: &Ctx, term: &Term) -> Result<Option<usize>> {
    use stitchwort_core::native::Native;
    if crate::queue::unfilled_in_term(cx, term)?.is_none() {
        return Ok(None);
    }
    let g = cx.g();
    let products: Vec<(&Term, &Term)> = (term.subterms())
        .filter_map(|(t, under)| match (t.spine(), under) {
            ((Term::Def(f), args), 0) if g.env.builtins().native(*f) == Some(Native::Mul) => {
                let [a, b] = args[..] else { return None };
                Some((a, b))
            }
            _ => None,
        })
        .collect();
    // From the innermost: to ask for the value of a factor that waits itself
    // is what this is to avoid.
    for (a, b) in products.into_iter().rev() {
        if let Some(blocker) = crate::queue::unfilled_in_term(cx, b)?
            && let Value::Nat(k) = force(&g, cx.eval(a)?)?
            && *k >= BigUint::from(LARGE_MULTIPLE)
        {
            return Ok(Some(blocker));
        }
    }
    Ok(None)
}

/// The type of a group built at an unknown type (K4), waiting to be said:
/// nothing to resume (the group is built), only its `Nat` default, in the
/// ladder after the field-name rule (D2013), as its literals have.
struct GroupType {
    t: Value,
    span: Span,
    /// The literals in the group, which took the `Nat` default with it.
    leaves: Vec<HeaderLiteral>,
}

impl crate::queue::Check for GroupType {
    fn resume(&self, _cx: &mut Ctx) -> Result<crate::queue::Resumed> {
        Ok(crate::queue::Resumed::Holds)
    }

    fn default_priority(&self) -> Option<crate::queue::Priority> {
        Some(crate::queue::Priority::Nat)
    }

    fn apply_default(&self, cx: &mut Ctx) -> Result<bool> {
        debug_assert!(
            cx.e.attempt.queue.settling(),
            "a group's type was defaulted outside invariant 7's points"
        );
        let meta = head_meta(cx, &self.t)?;
        if !cx.unify(&num_type(cx, Kind::Nat)?, &self.t)? {
            return Ok(false);
        }
        cx.e.note_lint_nat_defaulted_group(self.span);
        if let Some(meta) = meta {
            cx.e.attempt.defaulted.borrow_mut().push(Defaulted {
                meta,
                span: self.span,
                literal: None,
                leaves: self.leaves.clone(),
            });
        }
        Ok(true)
    }
}

/// The unknown at the head of `v`, if it is one.
pub(crate) fn head_meta(cx: &Ctx, v: &Value) -> Result<Option<usize>> {
    Ok(match force(&cx.g(), v.clone())? {
        Value::Neutral(Head::Meta(m), _) => Some(m),
        _ => None,
    })
}

/// `a = b`, `a != b` or `a == b`, with both sides of type `t`.
fn equation(cx: &mut Ctx, op: BinOp, a: Term, b: Term, t: &Value) -> Result<(Term, Value)> {
    let prop = Value::Sort(Sort::Prop);
    let ty = cx.quote_or_written(t)?;
    let eq = Term::Eq(Some(Rc::new(ty)), Rc::new(a), Rc::new(b));
    match op {
        BinOp::Eq => Ok((eq, prop)),
        // `a != b` means `Not (a = b)`.
        BinOp::Ne(form) => {
            // Remember that the source wrote `!=`, not `≠`, so a message
            // that quotes it is given only where the source says so
            // (SW-3125).
            if form.is_ascii() {
                cx.e.decl.note_ne_ascii(cx.span);
            }
            let not = builtin_def(cx, Builtin::Not)?;
            Ok((Term::app(Term::Def(not), eq), prop))
        }
        // `a == b` is `holds d`, for a decision procedure `d` for `a = b`,
        // found as for `if h : a = b`.
        // The search sees the operands as variables where it can
        // (`bind.rs`), so they aren't computed here or by the kernel.
        // An operand still waiting (a literal whose type nothing has said
        // yet, K4) is waited for (`check::decide_or_wait`), so the search
        // sees it as written, as it would have had nothing waited.
        _ => {
            let bool_ty = Value::Data(builtin_data(cx, Builtin::Bool)?, Vec::new().into());
            if crate::check::decision_blocker(cx, &eq, crate::check::Depth::Written)?.is_some() {
                let span = cx.span;
                let waiting = crate::check::decide_or_wait(
                    cx,
                    span,
                    &eq,
                    &bool_ty,
                    crate::check::Depth::Written,
                )?;
                return Ok((waiting, bool_ty));
            }
            let decision = crate::bind::decide(cx, &eq)?;
            Ok((decision.into_bool(cx, eq)?, bool_ty))
        }
    }
}

/// Runs `f`, or if it fails (other than by running out of resources),
/// undoes what it did (`undo.rs`) and gives `None`.
pub(crate) fn attempt<T>(cx: &mut Ctx, f: impl FnOnce(&mut Ctx) -> Result<T>) -> Result<Option<T>> {
    crate::undo::attempt(cx, f)
}

/// [`infer_leaf`], unless leaf `i` is to wait for the other sides
/// ([`Reading::OthersFirst`]): then it is left as it was, and `set_aside` says
/// so. That a number literal in it makes a leaf wait (`has_number`) must not be
/// what decides whether `Some (x != y) = Some True` is between `Bool`s.
fn infer_or_set_aside(
    cx: &mut Ctx,
    g: &mut Group,
    i: usize,
    equality: bool,
    set_aside: &Cell<bool>,
) -> Result<Option<(Value, Decider)>> {
    let expr = g.leaves[i].expr;
    if g.reading != Reading::OthersFirst || !equality || !has_comparison(expr) {
        return infer_leaf(cx, g, i, equality);
    }
    let snapshot = crate::undo::Snapshot::take(cx);
    let found = infer_leaf(cx, g, i, equality);
    let waits = match &found {
        Ok(Some((ty, _))) => of_propositions(cx, ty)?,
        Ok(None) => false,
        // A pair's parts are data, so one with a comparison can't be inferred.
        Err(e) => !crate::undo::fatal(e) && contains(expr, pairs_a_comparison),
    };
    // Each level of equations inside equations that waits is read twice.
    if !waits || nested_comparisons(expr) > MAX_NESTED || snapshot.drafted_since(cx) {
        return found;
    }
    snapshot.restore(cx);
    g.leaves[i].state = State::Waiting;
    g.leaves[i].aside = true;
    set_aside.set(true);
    Ok(None)
}

/// How many comparisons deep a side may be and still wait for the others.
const MAX_NESTED: usize = 4;

/// How many comparisons, each inside the one before, `expr` has: 2 for `Some
/// (Some (a < b) = Some c)`.
fn nested_comparisons(expr: &Expr) -> usize {
    let found = std::cell::RefCell::new(Vec::new());
    contains(expr, |e| {
        if is_proposition(e) {
            found.borrow_mut().push(e.span());
        }
        false
    });
    let mut found = found.into_inner();
    found.sort_by_key(|s| (s.start, std::cmp::Reverse(s.end)));
    let (mut around, mut deepest) = (Vec::new(), 0);
    for span in found {
        while around.last().is_some_and(|end| *end < span.end) {
            around.pop();
        }
        around.push(span.end);
        deepest = deepest.max(around.len());
    }
    deepest
}

fn pairs_a_comparison(expr: &Expr) -> bool {
    matches!(expr, Expr::Tuple(a, b, _) if is_proposition(a) || is_proposition(b))
}

/// Whether `ty` is a type of data made of propositions: `Option Prop`, `List
/// (Option Prop)`.
fn of_propositions(cx: &Ctx, ty: &Value) -> Result<bool> {
    let g = cx.g();
    let Value::Data(_, args) = force(&g, ty.clone())? else {
        return Ok(false);
    };
    let mut pending: Vec<Value> = args.to_vec();
    while let Some(arg) = pending.pop() {
        match force(&g, arg)? {
            Value::Sort(Sort::Prop) => return Ok(true),
            Value::Data(_, args) => pending.extend(args.iter().cloned()),
            _ => {}
        }
    }
    Ok(false)
}

/// Infers leaf `i` (steps 2 and 4): the decision it makes, if any. A leaf
/// that can't be inferred is left for step 5, with everything its attempt
/// did undone.
fn infer_leaf(
    cx: &mut Ctx,
    g: &mut Group,
    i: usize,
    equality: bool,
) -> Result<Option<(Value, Decider)>> {
    let expr = g.leaves[i].expr;
    let (term, ty) = match speculate(cx, expr, g.leaves[i].passed)? {
        Ok(found) => found,
        Err(e) => {
            g.leaves[i].state = State::Failed(e);
            return Ok(None);
        }
    };
    let decision = match classify(cx, &ty)? {
        Class::Num(kind) => Some((num_type(cx, kind)?, Decider::Leaf(i))),
        Class::Unknown => None,
        Class::Other if equality => Some((ty.clone(), Decider::Leaf(i))),
        // Its own arithmetic (`quantity.rs`), which the caller takes over.
        Class::Other
            if (g.arith || g.minus.is_some()) && quantity::quantity_of(cx, &ty)?.is_some() =>
        {
            Some((ty.clone(), Decider::Leaf(i)))
        }
        Class::Other => match g.unsupported(cx, &ty)? {
            None => Some((ty.clone(), Decider::Leaf(i))),
            Some(why) => return Err(unsupported_leaf(cx, g, i, &ty, why)),
        },
    };
    g.leaves[i].state = State::Inferred(term, ty);
    Ok(decision)
}

/// The error for leaf `i` of type `ty`, which the group's operators don't
/// support ([`Group::unsupported`]).
fn unsupported_leaf(cx: &Ctx, g: &Group, i: usize, ty: &Value, why: Unsupported) -> Diagnostic {
    let (missing, notes) = why;
    let title = if missing == Some("Neg") {
        neg_title()
    } else {
        operator_title(g.unsupported_op(g.leaves[i].op))
    };
    let span = g.leaves[i].expr.span();
    let error = Diagnostic::error("E-TYPE-MISMATCH", title)
        .with_label(span, format!("this is `{}`", cx.show(ty)));
    let error = cx.with_text_fixed_use_label(error, span);
    let error = crate::effects::marked_unrun(cx, ty, error);
    notes.into_iter().fold(error, Diagnostic::with_note)
}

/// Infers leaf `i` in pass 1 of a group with a prefix `-`: its term and
/// type, or `None` if it can't be inferred (left for later, with everything
/// its attempt did undone). Unlike [`infer_leaf`], a type the group's
/// operators don't support isn't an error here: the leaf is checked against
/// the group's type at the end.
fn probe_leaf(cx: &mut Ctx, g: &mut Group, i: usize) -> Result<Option<(Term, Value)>> {
    match speculate(cx, g.leaves[i].expr, g.leaves[i].passed)? {
        Ok(found) => Ok(Some(found)),
        Err(e) => {
            g.leaves[i].state = State::Failed(e);
            Ok(None)
        }
    }
}

/// Step 3 of a group with a prefix `-` that nothing has decided: the first
/// leaf with a number literal inside it (`-(up 1 2)`, which pass 1 skips)
/// whose inferred type is a `Float`, or is not a number but has the
/// instances the group's operators need, decides it (SW-5844, SW-5865,
/// D3943). Any other leaf's attempt is
/// undone, since inferring it may have made its literals `Nat` (`-(id 1)`),
/// and the `-` makes the group an `Int` as before. An `Int` or `Nat`
/// leaf doesn't decide here, so `-(id 4)` is still an `Int`: only an operand
/// whose type is already `Float` decides, as `-(Float.ofInt 5)` does.
fn minus_leaf_decides(cx: &mut Ctx, g: &mut Group) -> Result<Option<(Value, Decider)>> {
    if !g.generic(cx) && !g.may_be_rat(cx) {
        return Ok(None);
    }
    for i in 0..g.leaves.len() {
        let leaf = &g.leaves[i];
        if leaf.bare
            || !matches!(leaf.state, State::Waiting)
            || g.waits(i)
            || !has_number(leaf.expr)
            || hopeless(leaf.expr)
        {
            continue;
        }
        let snapshot = crate::undo::Snapshot::take(cx);
        // A leaf that can't be inferred is checked against the `Int` as
        // before, which may go better.
        let (term, ty) = match speculate(cx, g.leaves[i].expr, g.leaves[i].passed) {
            Ok(Ok(found)) => found,
            Ok(Err(_)) => continue,
            Err(e) if crate::undo::fatal(&e) || snapshot.drafted_since(cx) => return Err(e),
            Err(_) => {
                snapshot.restore(cx);
                continue;
            }
        };
        let decides = match classify(cx, &ty)? {
            Class::Other => {
                quantity::quantity_of(cx, &ty)?.is_none() && g.unsupported(cx, &ty)?.is_none()
            }
            // Reached without `generic` only to look for a `Rat`.
            Class::Num(Kind::Float) => g.generic(cx),
            _ => false,
        };
        if decides {
            g.leaves[i].state = State::Inferred(term, ty.clone());
            return Ok(Some((ty, Decider::Leaf(i))));
        }
        if snapshot.drafted_since(cx) {
            // Its drafts can't be taken back: it stays inferred, as pass 1
            // leaves the leaves it tries.
            g.leaves[i].state = State::Inferred(term, ty);
        } else {
            snapshot.restore(cx);
        }
    }
    Ok(None)
}

/// Infers `expr`, or `Ok(Err(…))` if it can't be inferred, undoing whatever
/// the attempt did to metavariables and auto obligations: unification isn't
/// atomic, so a failed attempt may have solved some. A `passed` leaf (an
/// operand of `=` that is a computation, D1140 (a)) isn't run.
fn speculate(
    cx: &mut Ctx,
    expr: &Expr,
    passed: bool,
) -> Result<std::result::Result<(Term, Value), Diagnostic>> {
    let snapshot = crate::undo::Snapshot::take(cx);
    let inferred = if passed {
        crate::check::infer_unrun(cx, expr)
    } else {
        infer(cx, expr)
    }
    .and_then(|(term, ty)| insert(cx, term, ty));
    match inferred {
        Ok(found) => Ok(Ok(found)),
        Err(e) if e.kind == ErrorKind::CannotInfer => {
            snapshot.restore(cx);
            crate::queue::note_leaf_uninferred(cx.e);
            Ok(Err(e))
        }
        Err(e) => Err(e),
    }
}

/// Checks leaf `i` against the group's type `t`, saying what decided `t`
/// if the leaf doesn't fit.
fn check_leaf(
    cx: &mut Ctx,
    g: &Group,
    i: usize,
    t: &Value,
    decider: Decider,
    what: &str,
) -> Result<Term> {
    let expr = g.leaves[i].expr;
    // A local variable is inferred, so a mismatch can say what it is.
    if let Expr::Var(name) = expr
        && cx.lookup(&name.text).is_some()
        && (matches!(classify(cx, t)?, Class::Num(_)) || is_rat(cx, t)?)
    {
        let (term, ty) = infer(cx, expr)?;
        let (term, ty) = insert(cx, term, ty)?;
        if !unify_leaf(cx, &ty, t)? {
            return Err(mixed(cx, g, i, &ty, t, decider, what));
        }
        return Ok(term);
    }
    // A side of an `=` between propositions isn't one a `Bool` is read as a
    // proposition at (docs/proposals/bool-as-proposition.md §4.1).
    let mut sides = Vec::new();
    if matches!(force(&cx.g(), t.clone())?, Value::Sort(Sort::Prop)) {
        crate::logic::equation_side(cx, expr, &mut sides);
    }
    crate::check::without_coercion(cx, sides, |cx| {
        crate::queue::framed(
            cx,
            |cx| check(cx, expr, t),
            |_| LeafFrame {
                leaf: expr.clone(),
                decided: decided_leaf(g, decider).map(|(e, op)| (e.clone(), op)),
                t: t.clone(),
                decider,
                what: what.to_string(),
            },
        )
    })
}

/// What decided a group's type, if a leaf did: that leaf's expression and
/// operator.
fn decided_leaf<'a>(g: &Group<'a>, decider: Decider) -> Option<(&'a Expr, &'static str)> {
    match decider {
        Decider::Leaf(j) => Some((g.leaves[j].expr, g.leaves[j].op)),
        _ => None,
    }
}

/// A group's leaf checked against the group's type, as an error frame
/// (D2091): [`check_leaf`]'s explanation of what decided the type, also for
/// a check inside the leaf that waits and fails later.
struct LeafFrame {
    leaf: Expr,
    decided: Option<(Expr, &'static str)>,
    t: Value,
    decider: Decider,
    what: String,
}

impl crate::queue::ErrorFrame for LeafFrame {
    fn map(&self, cx: &mut Ctx, e: Diagnostic) -> Diagnostic {
        let decided = self.decided.as_ref().map(|(e, op)| (e, *op));
        if let Some(d) = prop_not_equal(cx, &e, &self.leaf, &self.t, decided) {
            d
        } else if e.code == "E-TYPE-MISMATCH" && e.primary_span() == Some(self.leaf.span()) {
            let at = decided.map(|(e, _)| e.span());
            decided_by(cx, e, &self.t, self.decider, at, &self.what)
        } else {
            e
        }
    }
}

/// `leaf` isn't a proposition, but the group is on propositions because
/// another side, `decided` (with its operator), is `x != y`, which in a
/// statement is `Not (x = y)`: the error is reported at that `!=`, saying
/// how to get the `Bool` instead, unless `leaf` isn't a `Bool` either, which
/// the `Bool` would be no better beside.
fn prop_not_equal(
    cx: &mut Ctx,
    e: &Diagnostic,
    leaf: &Expr,
    t: &Value,
    decided: Option<(&Expr, &str)>,
) -> Option<Diagnostic> {
    if !matches!(e.code, "E-NOT-A-TYPE" | "E-TYPE-MISMATCH")
        || !matches!(force(&cx.g(), t.clone()), Ok(Value::Sort(Sort::Prop)))
    {
        return None;
    }
    let (mut decided, op) = decided?;
    while let Expr::Bracketed(inner, _) = decided {
        decided = inner;
    }
    let Expr::Binary(BinOp::Ne(form), ..) = decided else {
        return None;
    };
    let written = match form {
        NeForm::Ascii => "!=",
        NeForm::Unicode => "≠",
    };
    let said = Diagnostic::error(
        "E-NOT-A-TYPE",
        format!("in a statement, `{written}` is the proposition, not a `Bool`"),
    )
    .with_label(
        decided.span(),
        format!(
            "this `{written}` is `Not (… = …)`, a proposition, so this `{op}` compares \
             propositions"
        ),
    );
    if let Some(ty) = type_but_bool(cx, leaf) {
        return Some(said.with_label(leaf.span(), format!("but this has type `{ty}`")));
    }
    Some(
        said.with_label(leaf.span(), "but this isn't a proposition")
            .with_note(format!(
                "for the `Bool` that `{written}` computes, ascribe it: `((x {written} y): \
                 Bool)`; or compare with `==` instead, as `(x == y) = False`"
            )),
    )
}

/// The type of `expr`, as shown, if it is known and isn't `Bool`. Only for a
/// message: nothing of the look is kept.
fn type_but_bool(cx: &mut Ctx, expr: &Expr) -> Option<String> {
    crate::matching::near::unnoticed(cx, |cx| {
        crate::matching::near::aside(cx, |cx| {
            let (term, ty) = infer(cx, expr)?;
            let (_, ty) = insert(cx, term, ty)?;
            let known = match force(&cx.g(), ty.clone())? {
                Value::Data(..) => !crate::membership::is_bool(cx, &ty)?,
                _ => false,
            };
            Ok(known.then(|| cx.show(&ty)))
        })
    })
}

/// Leaf `i`, of type `found`, isn't the group's type `t`.
fn mixed(
    cx: &Ctx,
    g: &Group,
    i: usize,
    found: &Value,
    t: &Value,
    decider: Decider,
    what: &str,
) -> Diagnostic {
    let span = g.leaves[i].expr.span();
    let d = match (classify(cx, found), classify(cx, t)) {
        (Ok(Class::Num(f)), Ok(Class::Num(k))) => {
            Diagnostic::error("E-TYPE-MISMATCH", "type mismatch")
                .with_label(
                    span,
                    format!(
                        "this is {}, but this {what} is on `{}`",
                        f.name(),
                        cx.show(t)
                    ),
                )
                .with_note(match (f, k) {
                    (Kind::Nat, Kind::Int) => {
                        "a `Nat` becomes an `Int` with `.toInt`, as in `n.toInt`"
                    }
                    (Kind::Int, Kind::Nat) => {
                        "an `Int` becomes a `Nat` with `Int.toNat` (negatives become 0) or \
                     `Int.toNatChecked`"
                    }
                    (Kind::Nat, Kind::Float) => {
                        "a `Nat` becomes a `Float` with `Float.ofNat`, as in `Float.ofNat n`"
                    }
                    (Kind::Int, Kind::Float) => {
                        "an `Int` becomes a `Float` with `Float.ofInt`, as in `Float.ofInt i`"
                    }
                    _ => {
                        "a `Float` becomes an `Int` with `Float.toInt`, which is `None` unless \
                     it is a whole number"
                    }
                })
        }
        _ => {
            let d = Diagnostic::error("E-TYPE-MISMATCH", "type mismatch").with_label(
                span,
                format!(
                    "expected `{}`, but this has type `{}`",
                    cx.show(t),
                    cx.show(found)
                ),
            );
            match rat_note(cx, g, i, found, t, decider) {
                Some(note) => d.with_note(note),
                None => d,
            }
        }
    };
    let d = crate::effects::marked_awaiting(cx, found, d);
    let d = explain_default(cx, d, &[found]);
    let at = decided_leaf(g, decider).map(|(e, _)| e.span());
    decided_by(cx, d, t, decider, at, what)
}

/// How to mix a `Rat` with the other numbers, when leaf `i` of type `found`
/// isn't the group's type `t` and one of them is the library's `Rat`: a
/// `Nat` or `Int` becomes one with `.toRat`, named on the operand that
/// isn't the `Rat` where it is a variable.
fn rat_note(
    cx: &Ctx,
    g: &Group,
    i: usize,
    found: &Value,
    t: &Value,
    decider: Decider,
) -> Option<String> {
    let (other, operand) = if is_rat(cx, t).ok()? {
        (found, Some(g.leaves[i].expr))
    } else if is_rat(cx, found).ok()? {
        (t, decided_leaf(g, decider).map(|(e, _)| e))
    } else {
        return None;
    };
    let name = match operand {
        Some(Expr::Var(name)) => name.text.as_str(),
        _ => "n",
    };
    Some(match classify(cx, other).ok()? {
        Class::Num(kind @ (Kind::Nat | Kind::Int)) => format!(
            "{} becomes a `Rat` with `.toRat`, as in `{name}.toRat`",
            kind.name()
        ),
        Class::Num(Kind::Float) => "a `Float` doesn't mix with a `Rat`; a decimal where a `Rat` \
                                    is expected is that fraction exactly, as in `(0.5: Rat)`"
            .to_string(),
        _ => return None,
    })
}

/// Adds to `d` what decided the group's type `t`; `at` is where the leaf
/// that decided it is, if one did.
fn decided_by(
    cx: &Ctx,
    d: Diagnostic,
    t: &Value,
    decider: Decider,
    at: Option<Span>,
    what: &str,
) -> Diagnostic {
    let shown = cx.show(t);
    match (decider, at) {
        (Decider::Expected, _) => d.with_note(format!(
            "this {what} is on `{shown}` because `{shown}` is expected here"
        )),
        (Decider::Leaf(_), Some(at)) => {
            d.with_label(at, format!("this {what} is on `{shown}` because of this"))
        }
        (Decider::Leaf(_), None) => d,
        (Decider::Minus(span), _) => d.with_label(span, "this `-` makes it an `Int`"),
        (Decider::Scale(span, op), _) => d.with_label(
            span,
            format!("this `{op}` scales by a plain `{shown}`, so this side is one"),
        ),
        (Decider::Default, _) => {
            // Still unknown while the group waits: it would become `Nat`.
            let shown = match classify(cx, t) {
                Ok(Class::Unknown) | Err(_) => "Nat".to_string(),
                _ => shown,
            };
            d.with_note(format!(
                "this {what} is on `{shown}` because nothing in it says otherwise"
            ))
        }
    }
}

/// Assembles the term for `node`, on the type `t` (the number type `kind`,
/// if it's one).
fn build(
    cx: &mut Ctx,
    node: Node,
    t: &Value,
    kind: Option<Kind>,
    leaves: &mut [Option<Term>],
) -> Result<Term> {
    cx.g().machine.budget.nesting(PASS)?;
    match node {
        Node::Leaf(i) => Ok(leaves[i].take().expect("each leaf is used once")),
        Node::Op(op, a, b, span) => {
            let a = build(cx, *a, t, kind, leaves)?;
            let b = build(cx, *b, t, kind, leaves)?;
            // The obligation `d != 0` of `/` and `%`, or a missing instance,
            // is reported at the operation.
            let saved = std::mem::replace(&mut cx.span, span);
            let term = operator(cx, op, t, kind, a, b);
            cx.span = saved;
            let term = term?;
            if let (Term::Def(id), _) = term.spine() {
                cx.e.note_operator(span, *id);
            }
            Ok(Term::Loc(span, Rc::new(term)))
        }
        Node::Neg(x, span) => {
            let x = build(cx, *x, t, kind, leaves)?;
            let saved = std::mem::replace(&mut cx.span, span);
            let term = negation(cx, t, kind, x);
            cx.span = saved;
            let term = term?;
            if let (Term::Def(id), _) = term.spine() {
                cx.e.note_operator(span, *id);
            }
            Ok(Term::Loc(span, Rc::new(term)))
        }
    }
}

/// `-x` on the type `t` (the number type `kind`, if it's one): the field
/// `neg` of the `Neg` dictionary found for `t`, projected if it's a global
/// instance, as [`operator`] builds `-`'s `Sub.sub`. On `Int` with no `Neg`
/// dictionary in scope that can only be `Int.neg`, built directly; `Float`
/// has no `Neg` (it has no `Add`), and its `-x` is the primitive.
fn negation(cx: &mut Ctx, t: &Value, kind: Option<Kind>, x: Term) -> Result<Term> {
    if kind == Some(Kind::Float) {
        return Ok(Term::app(Term::Def(float_def(cx, Builtin::FloatNeg)?), x));
    }
    if let Some(interface) = crate::interfaces::library_interface(cx.e, "Std.Neg") {
        let dictionary = match kind {
            None => true,
            Some(_) => {
                let head = builtin_data(cx, Builtin::Int)?;
                crate::interfaces::instance_ready(cx.e, interface, head)
                    && (cx.e.options.uniform_operators
                        || crate::interfaces::local_dictionary(cx, interface)?)
            }
        };
        if dictionary {
            return crate::interfaces::method_call(cx, interface, "neg", t, vec![x], Some(cx.span))
                .map_err(|e| {
                    if e.code == "E-INSTANCE-NONE" {
                        e.with_note(
                        "prefix `-` is `Neg.neg`, from the `Neg` instance for its operand's type",
                    )
                    } else {
                        e
                    }
                });
        }
    }
    if kind.is_none() {
        return Err(cx.error(
            "E-TYPE-MISMATCH",
            neg_title(),
            format!("this is on `{}`", cx.show(t)),
        ));
    }
    Ok(Term::app(Term::Def(builtin_def(cx, Builtin::IntNeg)?), x))
}

/// `a op b` on the type `t` (the number type `kind`, if it's one).
///
/// `+`, `-`, `*`, `<` and `<=` mean the field `add`, `sub`, `mul`,
/// `lessThan` or `lessEq` of the dictionary of `Add`, `Sub`, `Mul` or `Ord`
/// that §5.5 finds for
/// `t`, projected if it's a global instance (docs/proposals/interfaces.md
/// §5.13: `Nat.add a b`). On `Nat` and `Int`, with no dictionary of the
/// interface in scope, §5.5 can only find the library's instance, whose
/// fields are the built-in operations, so the projection's term is built
/// directly; so it is in the prelude before those instances are ready
/// (the bootstrap phase, D187). The rest are on `Nat` and `Int` only.
fn operator(
    cx: &mut Ctx,
    op: BinOp,
    t: &Value,
    kind: Option<Kind>,
    a: Term,
    b: Term,
) -> Result<Term> {
    // `Float` has no `Add` or `Mul`: doubles break their laws
    // (docs/proposals/float.md §2.4). Its `+ - * / %` are the primitives
    // (`/` and `%` need no proof: `1.0 / 0.0` is `Float.infinity`).
    // `<` and `<=` go through `Ord`, as on any other type.
    if kind == Some(Kind::Float) {
        let prim = match op {
            BinOp::Add => Builtin::FloatAdd,
            BinOp::Sub => Builtin::FloatSub,
            BinOp::Mul => Builtin::FloatMul,
            BinOp::Div => Builtin::FloatDiv,
            BinOp::Mod => Builtin::FloatRem,
            BinOp::Lt | BinOp::Le => Builtin::Float,
            _ => {
                return Err(cx.error(
                    "E-TYPE-MISMATCH",
                    format!("`{}` isn't defined on `Float`", op_text(op)),
                    "this is on `Float`",
                ));
            }
        };
        if prim != Builtin::Float {
            return apply_def(cx, float_def(cx, prim)?, vec![a, b]);
        }
    }
    // `Rat`'s `/` is exact, and total: dividing by 0 gives 0 (D3999). It
    // has no `%`. Its other operators are its instances'.
    if kind.is_none() && matches!(op, BinOp::Div | BinOp::Mod) && is_rat(cx, t)? {
        if op == BinOp::Mod {
            return Err(rat_remainder(cx));
        }
        return apply_def(cx, rat_def(cx, Builtin::RatDiv)?, vec![a, b]);
    }
    let through = match op {
        BinOp::Add => Some(("Std.Add", "add")),
        BinOp::Sub => Some(("Std.Sub", "sub")),
        BinOp::Mul => Some(("Std.Mul", "mul")),
        BinOp::Lt => Some(("Std.Ord", "lessThan")),
        BinOp::Le => Some(("Std.Ord", "lessEq")),
        _ => None,
    };
    if let Some((path, field)) = through
        && let Some(interface) = crate::interfaces::library_interface(cx.e, path)
    {
        let dictionary = match kind {
            None | Some(Kind::Float) => true,
            Some(k) => {
                let head = match k {
                    Kind::Nat => nat(cx)?,
                    Kind::Int | Kind::Float => builtin_data(cx, Builtin::Int)?,
                };
                crate::interfaces::instance_ready(cx.e, interface, head)
                    && (cx.e.options.uniform_operators
                        || crate::interfaces::local_dictionary(cx, interface)?)
            }
        };
        if dictionary {
            return crate::interfaces::method_call(
                cx,
                interface,
                field,
                t,
                vec![a, b],
                Some(cx.span),
            )
            .map_err(|e| {
                    if e.code == "E-INSTANCE-NONE" {
                        let name = path.trim_start_matches("Std.");
                        e.with_note(format!(
                            "`{}` is `{name}.{field}`, from the `{name}` instance for the operands' type",
                            op_text(op)
                        ))
                    } else {
                        e
                    }
                },
            );
        }
    }
    let Some(kind) = kind else {
        return Err(cx.error(
            "E-TYPE-MISMATCH",
            operator_title(op_text(op)),
            format!("this is on `{}`", cx.show(t)),
        ));
    };
    let builtin = match (op, kind) {
        (BinOp::Add, Kind::Nat) => Builtin::Add,
        (BinOp::Sub, Kind::Nat) => Builtin::Sub,
        (BinOp::Mul, Kind::Nat) => Builtin::Mul,
        (BinOp::Div, Kind::Nat) => Builtin::Div,
        (BinOp::Mod, Kind::Nat) => Builtin::Mod,
        (BinOp::Lt, Kind::Nat) => Builtin::LessThan,
        (BinOp::Le, Kind::Nat) => Builtin::LessEq,
        (BinOp::Add, Kind::Int) => Builtin::IntAdd,
        (BinOp::Sub, Kind::Int) => Builtin::IntSub,
        (BinOp::Mul, Kind::Int) => Builtin::IntMul,
        (BinOp::Div, Kind::Int) => Builtin::IntDiv,
        (BinOp::Mod, Kind::Int) => Builtin::IntMod,
        (BinOp::Lt, Kind::Int) => Builtin::IntLessThan,
        (BinOp::Le, Kind::Int) => Builtin::IntLessEq,
        _ => unreachable!("only arithmetic and ordering operators"),
    };
    apply_def(cx, builtin_def(cx, builtin)?, vec![a, b])
}

/// `id args`, with any implicit or auto parameters after them inserted.
fn apply_def(cx: &mut Ctx, id: DefId, args: Vec<Term>) -> Result<Term> {
    let g = cx.g();
    let mut term = Term::Def(id);
    let mut ty = g.def(id).ty_value().clone();
    for arg in args {
        let Value::Pi(_, Icit::Explicit, _, cod, _) = force(&g, ty)? else {
            unreachable!("built-in operators take two explicit arguments");
        };
        ty = cod.apply_lazy(&g, || eval(&g, &cx.env, &arg))?;
        term = Term::app(term, arg);
    }
    Ok(insert(cx, term, ty)?.0)
}

/// Whether inferring `expr` is sure to fail, so pass 1 doesn't try.
fn hopeless(expr: &Expr) -> bool {
    matches!(expr, Expr::Lam(..) | Expr::Record { base: None, .. })
}

/// Whether `expr` contains a numeric literal anywhere.
pub(crate) fn has_number(expr: &Expr) -> bool {
    contains(expr, |e| matches!(e, Expr::Num(..) | Expr::Float(..)))
}

/// Whether `expr` contains a lambda whose parameters' types aren't written,
/// or a section, anywhere.
pub(crate) fn has_lambda(expr: &Expr) -> bool {
    contains(expr, |e| matches!(e, Expr::Lam(..)))
}

/// Whether `wanted` holds of `expr` or of an expression inside it.
pub(crate) fn contains(expr: &Expr, wanted: impl Fn(&Expr) -> bool) -> bool {
    let mut stack = vec![expr];
    while let Some(e) = stack.pop() {
        if wanted(e) {
            return true;
        }
        match e {
            Expr::Num(..)
            | Expr::Float(..)
            | Expr::Var(_)
            | Expr::Str(..)
            | Expr::Include(..)
            | Expr::Char(..)
            | Expr::Type(..)
            | Expr::Prop(_)
            | Expr::Hole(_)
            | Expr::Goal(_)
            | Expr::Missing(_)
            | Expr::Unit(_) => {}
            Expr::App(a, b)
            | Expr::Arrow(a, b)
            | Expr::Binary(_, a, b, _)
            | Expr::Seq(a, b)
            | Expr::Pipe(a, b)
            | Expr::Tuple(a, b, _) => {
                stack.extend([&**a, &**b]);
            }
            Expr::Neg(a, _, _)
            | Expr::Bracketed(a, _)
            | Expr::Interpolated(a, _)
            | Expr::NamedArg(_, a, _, _)
            | Expr::Field(a, _, _) => stack.push(a),
            Expr::Lam(_, body, _) => stack.push(body),
            Expr::TypedLam(_, _, ty, body, _) => stack.extend([&**ty, &**body]),
            Expr::Pi { dom, cod, .. } => stack.extend([&**dom, &**cod]),
            Expr::If {
                cond,
                then,
                otherwise,
                ..
            } => stack.extend([&**cond, &**then, &**otherwise]),
            Expr::IfLine {
                cond, then, rest, ..
            } => stack.extend([&**cond, &**then, &**rest]),
            Expr::Ann(e, t, _) => stack.extend([&**e, &**t]),
            Expr::List(items, _) => stack.extend(items),
            Expr::Spread(e, _) => stack.push(e),
            Expr::Record { base, fields, .. } => {
                stack.extend(base.as_deref());
                stack.extend(fields.iter().map(|(_, e)| e));
            }
            Expr::CtorFields { base, fields, .. } => {
                stack.extend(base.as_deref());
                stack.extend(fields.iter().map(|(_, e)| e));
            }
            Expr::Effect(row, ty) => {
                stack.extend(&row.abilities);
                stack.push(ty);
            }
            Expr::Let {
                ty, value, body, ..
            } => {
                stack.extend(ty.as_deref());
                stack.extend([&**value, &**body]);
            }
            // The definitions are elaborated on their own.
            Expr::LocalDefs { body, .. } => stack.push(body),
            Expr::Omega { facts, .. } | Expr::Ring { facts, .. } => stack.extend(facts),
            Expr::Cases { body, .. } => stack.extend(body.as_deref()),
            Expr::Walk(w) => stack.extend(w.items.iter().chain(&w.body)),
            Expr::Facts(f) => stack.extend(f.items.iter().chain(&f.body)),
            Expr::Calc { first, steps, .. } => {
                stack.push(first);
                for step in steps {
                    stack.push(&step.rhs);
                    stack.extend(step.proof.as_ref());
                }
            }
            Expr::Rewrite {
                rules,
                target,
                body,
                ..
            } => {
                stack.extend(rules.iter().map(|r| &r.proof));
                stack.extend(target.as_deref());
                stack.extend(body.as_deref());
            }
            Expr::Match {
                scrutinees, alts, ..
            } => {
                stack.extend(scrutinees.iter().map(|s| &s.expr));
                stack.extend(alts.iter().flat_map(|a| a.guard.iter().map(|g| &g.cond)));
                stack.extend(alts.iter().filter_map(|a| a.body.as_ref()));
            }
            Expr::Induct { call, alts, .. } => {
                stack.push(call);
                stack.extend(alts.iter().map(|a| &a.body));
            }
            Expr::Handle { body, clauses, .. }
            | Expr::Reify {
                thunk: body,
                clauses,
                ..
            } => {
                stack.push(body);
                for clause in clauses {
                    stack.push(match clause {
                        stitchwort_syntax::ast::Clause::Return { body, .. }
                        | stitchwort_syntax::ast::Clause::Op { body, .. } => body,
                    });
                }
            }
        }
    }
    false
}

/// Whether `v` is an unknown applied to nothing but unknowns (`_ _`): a type
/// that names nothing the reader could compare with another.
pub(crate) fn all_unknown(cx: &Ctx, v: &Value) -> Result<bool> {
    let Value::Neutral(Head::Meta(_), spine) = force(&cx.g(), v.clone())? else {
        return Ok(false);
    };
    for elim in spine.iter() {
        match elim {
            stitchwort_core::value::Elim::App(arg, _) => {
                if !matches!(
                    force(&cx.g(), arg.clone())?,
                    Value::Neutral(Head::Meta(_), _)
                ) {
                    return Ok(false);
                }
            }
            _ => return Ok(false),
        }
    }
    Ok(true)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The expression `text` parses to, on a thread with room for a long
    /// chain's frames, as the debug builds have bigger ones.
    fn parse(text: &str) -> Expr {
        const STACK: usize = 16 * 1024 * 1024;
        let text = text.to_owned();
        std::thread::Builder::new()
            .stack_size(STACK)
            .spawn(move || {
                let mut sources = stitchwort_syntax::SourceMap::new();
                let file = sources.add("test", &text);
                let room = STACK - 4 * 1024 * 1024;
                stitchwort_syntax::parse_expression_within(file, &text, room).expect("parses")
            })
            .expect("a test thread")
            .join()
            .expect("the test thread parses")
    }

    /// A left-nested chain of `terms` ones joined by `op`.
    fn chain(op: &str, terms: usize) -> Expr {
        parse(&vec!["1"; terms].join(&format!(" {op} ")))
    }

    /// A chain is long past 1,000 terms.
    #[test]
    fn chain_note_at_a_thousand_and_one_terms() {
        assert_eq!(chain_note(&chain("+", 1_000)), None);
        assert_eq!(
            chain_note(&chain("+", 1_001)).as_deref(),
            Some("this sum has 1,001 terms; write long sums as a list, `[…].sum`")
        );
    }

    /// Each operator has its own wording.
    #[test]
    fn chain_note_wording_for_each_operator() {
        assert_eq!(
            chain_note(&chain("+", 1_001)).as_deref(),
            Some("this sum has 1,001 terms; write long sums as a list, `[…].sum`")
        );
        assert_eq!(
            chain_note(&chain("*", 1_001)).as_deref(),
            Some("this product has 1,001 terms; write long products as a list, `[…].product`")
        );
        assert_eq!(
            chain_note(&chain("-", 1_001)).as_deref(),
            Some("this chain has 1,001 terms; split it with `let`")
        );
    }

    /// A chain of mixed operators isn't one of the long chains the note is
    /// about, however long it is.
    #[test]
    fn chain_note_ignores_a_mixed_operator_chain() {
        let mixed = parse(&format!("1 * 1 + {}", vec!["1"; 1_000].join(" + ")));
        assert_eq!(chain_note(&mixed), None);
    }

    /// Passing an error through more than one nested chain adds the note
    /// only once.
    #[test]
    fn long_chain_note_is_added_once() {
        let expr = chain("+", 1_001);
        let d = Diagnostic::resource(stitchwort_syntax::Limit::Depth, "ran out of resources");
        let d = long_chain_note(&expr, d);
        let d = long_chain_note(&expr, d);
        let note = "this sum has 1,001 terms; write long sums as a list, `[…].sum`";
        assert_eq!(d.notes.iter().filter(|n| *n == note).count(), 1);
    }
}
