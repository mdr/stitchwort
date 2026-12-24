//! A getter section as a field value (docs/proposals/field-values.md,
//! D4204): where the expected type is the library's `FieldOf r a`, the
//! section `.owner` is the field `owner` of the record `r`: its name, its
//! getter and its setter together.
//!
//! The rule applies only at a lambda checked against a type that isn't a
//! function type, which was an error before it ([`section`]'s one caller,
//! `check::lambda_not_function`), and only when that type is `Std.FieldOf`.
//! Where the expected type is a function type or still unknown, a section
//! is elaborated as it always was.
//!
//! No kernel term is built here. A field is elaborated as the source a
//! user could have written, checked against the expected type like any
//! other expression:
//!
//! ```text
//! .owner         { steps = [{ place = 0, name = "owner" }],
//!                  get = .owner,
//!                  put = r x => { r | owner = x },
//!                  putGet = r x => byComputing,
//!                  getPut = r => byComputing,
//!                  putPut = r x y => byComputing }
//! .weight.grams  Std.FieldOf.then (.weight) (.grams)
//! ```
//!
//! The one value made by hand is the function type `r → a`, which the
//! section is checked against a second time so that the editor finds the
//! field under `.owner`; the term of that check is dropped, and no part of
//! it or of that type reaches the field's term.
//!
//! So the kernel checks that `get` and `put` are a field's (the three
//! laws), and the update's own rules refuse a field that a later field's
//! type mentions. What the kernel can't see is the name and the place:
//! they are text and a number this file writes, read from the same
//! declaration as the getter it was asked for, as a derived description's
//! names are (`marks.rs`).

use std::rc::Rc;

use stitchwort_core::value::{Closure, Head, force};
use stitchwort_core::{Icit, ProofMark, Term, Value};
use stitchwort_syntax::ast::{Alt, Expr, MatchKind, Name, NodeId, Pattern, SECTION, Scrutinee};
use stitchwort_syntax::{Diagnostic, Span};

use crate::check::{Ctx, Result, check};
use crate::{Elaborator, Global};

/// The library's function that joins two fields, by its full name.
const THEN: &str = "Std.FieldOf.then";

/// The hidden parameters of the generated `put` and proofs. Users can't
/// write the names, so they never capture one of theirs.
const RECORD: &str = "%record";
const VALUE: &str = "%value";
const OTHER: &str = "%other";

/// The section `expr` checked against `expected`, which isn't a function
/// type: the field it names if `expected` is a `Std.FieldOf`, and `None`
/// (the caller's "this is a function" error) for any other type.
pub(crate) fn section(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Option<Term>> {
    let Some((Global::Data(field_of), _)) = cx.e.scope.get("Std.FieldOf") else {
        return Ok(None);
    };
    let (record, holds) = match force(&cx.g(), expected.clone())? {
        Value::Data(d, params) if d == field_of && params.len() == 2 => {
            (params[0].clone(), params[1].clone())
        }
        _ => return Ok(None),
    };
    let Expr::Lam(params, body, span) = expr else {
        return Ok(None);
    };
    let span = *span;
    let Some(steps) = steps(body) else {
        return Err(not_a_read(expr, span));
    };
    // Which record isn't known yet: the section waits for it, as one
    // checked against a function from an unknown type does.
    if let Some(term) = crate::dot::queue_section(cx, expr, &record, expected)? {
        return Ok(Some(term));
    }
    let build = Build {
        span,
        param: &params[0],
    };
    let term = if let [first @ .., last] = &steps[..]
        && !first.is_empty()
    {
        // `.a.b.c` is `then (then (.a) (.b)) (.c)`: each step is checked
        // as a field of its own, once the step before has said what it
        // is a field of.
        let outer = first[1..]
            .iter()
            .fold(build.getter(first[0]), |outer, step| {
                build.then(outer, build.getter(step))
            });
        let joined = build.then(outer, build.getter(last));
        Elaborator::unnoted_in(cx, |cx| check(cx, &joined, expected))?
    } else {
        let name = steps[0];
        let found = find(cx, &record, name)?;
        let literal = build.literal(name, &found);
        Elaborator::unnoted_in(cx, |cx| check(cx, &literal, expected))
            .map_err(|error| error.with_note(as_field_note(name)))?
    };
    // What was checked is written nowhere, so nothing in it is noted for
    // navigation. The section as written is checked once more, as the
    // getter it also is, only for what that notes: hovering `.owner` and
    // going to its definition find the field, as in any section. The term
    // is dropped.
    let getter = Value::Pi(
        "record".into(),
        Icit::Explicit,
        Rc::new(record).into(),
        Closure {
            env: cx.env.as_slice().into(),
            body: Rc::new(cx.quote_folded(&holds)?.shift(&cx.g(), 1, 0)?),
        },
        ProofMark::Unknown,
    );
    check(cx, expr, &getter)?;
    Ok(Some(term))
}

/// The names of a section's body that only reads fields, `.a.b`, outermost
/// first; `None` if it does anything else (a call's arguments).
fn steps(body: &Expr) -> Option<Vec<&Name>> {
    let mut names = Vec::new();
    let mut e = body;
    loop {
        match e {
            Expr::Field(of, name, _) => {
                names.push(name);
                e = of;
            }
            Expr::Var(v) if v.text == SECTION && !names.is_empty() => {
                names.reverse();
                return Some(names);
            }
            _ => return None,
        }
    }
}

/// What the declaration of the record says about the field a section names.
struct Found {
    /// Its place among the record's fields that hold data.
    place: usize,
    /// Whether the record has eta, so that `{ r | f = r.f }` is `r` by
    /// computing alone.
    eta: bool,
}

/// The field `name` of the record type `record`, or the error saying why
/// `.name` isn't a field of it.
fn find(cx: &Ctx, record: &Value, name: &Name) -> Result<Found> {
    let g = cx.g();
    let forced = force(&g, record.clone())?;
    let d = match &forced {
        Value::Data(d, _) if g.data(*d).record() => *d,
        _ => {
            let what = match &forced {
                Value::Neutral(Head::Var(..), _) => "a type variable",
                Value::Data(..) => "a type with constructors",
                _ => "not a record",
            };
            return Err(Diagnostic::error(
                "E-NOT-A-FIELD",
                format!("`.{}` can't be a field here", name.text),
            )
            .with_label(
                name.span,
                format!(
                    "a field of `{}` is expected, which is {what}",
                    cx.show(record)
                ),
            )
            .with_note(
                "only a record's own field is a field value: a type declared with braces, \
                 `type Parcel = { owner: Text }`",
            ));
        }
    };
    if let Some(error) = cx.e.unfinished_record(d, name.span, "read a field of") {
        return Err(error);
    }
    let data = g.data(d);
    let ctor = &data.ctors()[0];
    let position = ctor.fields.iter().position(|(f, _)| **f == *name.text);
    let Some(position) = position else {
        let key = format!("{}.{}", cx.e.data_key(d), name.text);
        let shown = cx.show(record);
        let fields: Vec<String> = (ctor.fields.iter().zip(&ctor.field_erased))
            .filter(|(_, erased)| !**erased)
            .map(|((f, _), _)| format!("`{f}`"))
            .collect();
        let error = if cx.e.scope.get(&key).is_some() {
            Diagnostic::error(
                "E-NOT-A-FIELD",
                format!("`{}` is a function of `{shown}`, not a field", name.text),
            )
            .with_label(name.span, "a field is expected here")
            .with_note(format!(
                "a field value names something the record stores; `.{}` computes its answer",
                name.text
            ))
        } else {
            Diagnostic::error(
                "E-NOT-A-FIELD",
                format!("`{shown}` has no field `{}`", name.text),
            )
            .with_label(name.span, "a field is expected here")
        };
        return Err(error.with_note(format!(
            "the fields of `{shown}`: {}",
            if fields.is_empty() {
                "none".to_string()
            } else {
                fields.join(", ")
            }
        )));
    };
    if ctor.field_erased[position] {
        return Err(Diagnostic::error(
            "E-NOT-A-FIELD",
            format!("`.{}` can't be a field value", name.text),
        )
        .with_label(
            name.span,
            format!("`{}` holds a proof or a type, not data", name.text),
        )
        .with_note("a field value reads and replaces data that is there when the program runs"));
    }
    let place = ctor.field_erased[..position]
        .iter()
        .filter(|erased| !**erased)
        .count();
    Ok(Found {
        place,
        eta: data.eta(),
    })
}

/// The note on an error from checking the generated field, which the user
/// didn't write.
fn as_field_note(name: &Name) -> String {
    format!(
        "`.{f}` is read here as the field `{f}` itself (a `FieldOf`): its name, with how to \
         read it and how to replace it",
        f = name.text
    )
}

/// A section that calls something where a field is expected.
fn not_a_read(expr: &Expr, span: Span) -> Diagnostic {
    let name = expr.section_name().map_or("…", |n| n.text.as_str());
    Diagnostic::error(
        "E-NOT-A-FIELD",
        "a field is expected here, and this is a call",
    )
    .with_label(span, "this section does more than read fields")
    .with_note(format!(
        "a field value is written as the fields to read and nothing else, `.{name}` or \
         `.{name}.inner`: no arguments"
    ))
}

/// The expressions a field is elaborated as, all at the section's span.
struct Build<'a> {
    span: Span,
    /// The section's own hidden parameter.
    param: &'a Name,
}

impl Build<'_> {
    fn name(&self, text: &str) -> Name {
        Name {
            text: text.to_string(),
            span: self.span,
        }
    }

    fn var(&self, text: &str) -> Expr {
        Expr::Var(self.name(text))
    }

    fn lam(&self, params: &[&str], body: Expr) -> Expr {
        let params = params.iter().map(|p| self.name(p)).collect();
        Expr::Lam(params, Box::new(body), self.span)
    }

    /// `.name`: the section reading one field, with the written name's
    /// span, so that hovering it and going to its definition find the
    /// field.
    fn getter(&self, name: &Name) -> Expr {
        let read = Expr::Field(
            Box::new(Expr::Var(self.param.clone())),
            name.clone(),
            NodeId::fresh(),
        );
        Expr::Lam(vec![self.param.clone()], Box::new(read), self.span)
    }

    /// `Std.FieldOf.then outer inner`.
    fn then(&self, outer: Expr, inner: Expr) -> Expr {
        let head = Expr::App(Box::new(self.var(THEN)), Box::new(outer));
        Expr::App(Box::new(head), Box::new(inner))
    }

    /// `{ %record | name = %value }`.
    fn update(&self, name: &Name, value: Expr) -> Expr {
        Expr::Record {
            base: Some(Box::new(self.var(RECORD))),
            fields: vec![(name.clone(), value)],
            span: self.span,
        }
    }

    /// The record literal a one-step field is.
    fn literal(&self, name: &Name, found: &Found) -> Expr {
        let step = Expr::Record {
            base: None,
            fields: vec![
                (self.name("place"), Expr::Num(found.place.into(), self.span)),
                (self.name("name"), Expr::Str(name.text.clone(), self.span)),
            ],
            span: self.span,
        };
        let computing = || self.var(crate::check::BY_COMPUTING);
        // Without eta, `{ r | f = r.f }` is `r` only once `r` is taken
        // apart.
        let get_put = if found.eta {
            computing()
        } else {
            Expr::Match {
                scrutinees: vec![Scrutinee {
                    name: None,
                    expr: self.var(RECORD),
                }],
                alts: vec![Alt {
                    patterns: vec![Pattern::Record {
                        fields: Vec::new(),
                        rest: true,
                        span: self.span,
                    }],
                    guard: None,
                    body: Some(computing()),
                    span: self.span,
                }],
                span: self.span,
                kind: MatchKind::Match,
            }
        };
        let fields = vec![
            (self.name("steps"), Expr::List(vec![step], self.span)),
            (self.name("get"), self.getter(name)),
            (
                self.name("put"),
                self.lam(&[RECORD, VALUE], self.update(name, self.var(VALUE))),
            ),
            (self.name("putGet"), self.lam(&[RECORD, VALUE], computing())),
            (self.name("getPut"), self.lam(&[RECORD], get_put)),
            (
                self.name("putPut"),
                self.lam(&[RECORD, VALUE, OTHER], computing()),
            ),
        ];
        Expr::Record {
            base: None,
            fields,
            span: self.span,
        }
    }
}
