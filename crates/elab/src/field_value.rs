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
//! A field is elaborated as source, checked against the expected type like
//! any other expression, with one part a user can't write: the stamp
//! (`Std.FieldOf.Genuine`, an abstract type), which is why a field can't
//! be built or changed by hand ([`stamp`], the one kernel term built
//! here).
//!
//! ```text
//! .owner         { steps = [{ place = 0, name = "owner" }],
//!                  get = .owner,
//!                  put = r x => { r | owner = x },
//!                  putGet = r x => byComputing,
//!                  getPut = r => byComputing,
//!                  putPut = r x y => byComputing,
//!                  genuine = <the stamp> }
//! .weight.grams  Std.FieldOf.then (.weight) (.grams)
//! ```
//!
//! The one value made by hand is the function type `r → a` of each step,
//! which the step is checked against first, as the getter it also is: to
//! learn what the step holds (the record the next step starts at) and so
//! that the editor finds the field under `.owner`. The terms of those
//! checks are dropped, and no part of them reaches the field's term.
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
use stitchwort_syntax::{Diagnostic, Kind, Span};

use crate::check::{Ctx, Result, check};
use crate::{Elaborator, Global};

/// The library's function that joins two fields, by its full name.
const THEN: &str = "Std.FieldOf.then";

/// The stamp of a field written as a section, `Std.FieldOf.Genuine`'s one
/// constructor, as the generated literal names it. Users can't write the
/// name, so no expression of theirs reaches [`stamp`]; the constructor
/// itself is abstract, and naming it outside the library is `E-ABSTRACT`.
pub(crate) const STAMP: &str = "%genuine";

/// The library's type of stamps, by its full name.
const GENUINE: &str = "Std.FieldOf.Genuine";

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
    if let Some(term) = crate::dot::queue_section_with(cx, expr, &record, expected, |_, _| {
        record_unknown(&steps, span)
    })? {
        return Ok(Some(term));
    }
    let build = Build {
        span,
        param: &params[0],
    };
    // Each step in turn, before anything is generated: that the record it
    // starts at has the field ([`find`], whose errors are about fields),
    // and, by checking the step as the getter it also is, what it holds,
    // which is the record the next step starts at. These checks are of
    // what the user wrote, so they are what navigation notes: hovering
    // `.owner` and going to its definition find the field, as in any
    // section. Their terms are dropped.
    let mut of = record;
    let mut found = None;
    for (i, name) in steps.iter().enumerate() {
        found = Some(find(cx, &of, name)?);
        let to = if i + 1 == steps.len() {
            holds.clone()
        } else {
            cx.eval(&cx.fresh_meta())?
        };
        let getter = Value::Pi(
            "record".into(),
            Icit::Explicit,
            Rc::new(of).into(),
            Closure {
                env: cx.env.as_slice().into(),
                body: Rc::new(cx.quote_folded(&to)?.shift(&cx.g(), 1, 0)?),
            },
            ProofMark::Unknown,
        );
        check(cx, &build.getter(name), &getter)
            .map_err(|error| error.with_note(as_field_note(name)))?;
        of = to;
    }
    // What is checked from here on is written nowhere, so nothing in it is
    // noted for navigation.
    let term = if let [first, rest @ ..] = &steps[..]
        && !rest.is_empty()
    {
        // `.a.b.c` is `then (then (.a) (.b)) (.c)`: each step is a field
        // of its own, which comes back through this function.
        let joined = rest.iter().fold(build.getter(first), |outer, step| {
            build.then(outer, build.getter(step))
        });
        Elaborator::unnoted_in(cx, |cx| check(cx, &joined, expected))?
    } else {
        let name = steps[0];
        let found = found.expect("a section has a step");
        let literal = build.literal(name, &found);
        Elaborator::unnoted_in(cx, |cx| check(cx, &literal, expected))
            .map_err(|error| error.with_note(as_field_note(name)))?
    };
    Ok(Some(term))
}

/// [`STAMP`] checked against `expected`: the stamp's constructor, which
/// has no fields. The one kernel term this file builds; its type, which
/// says the steps, getter and setter it vouches for, is the type of the
/// `genuine` field of the literal it is written in, so the kernel checks
/// it against the literal's own `steps`, `get` and `put`.
pub(crate) fn stamp(cx: &Ctx, expected: &Value) -> Result<Term> {
    if let Some((Global::Data(genuine), _)) = cx.e.scope.get(GENUINE)
        && matches!(force(&cx.g(), expected.clone())?, Value::Data(d, _) if d == genuine)
    {
        return Ok(Term::ctor(genuine, 0, Vec::new()));
    }
    Err(
        Diagnostic::error("E-INTERNAL", "internal error: a field's stamp out of place")
            .with_label(cx.span, "here")
            .with_note("this is a bug in the compiler, not in your program"),
    )
}

/// A field section whose record nothing ever says.
fn record_unknown(steps: &[&Name], span: Span) -> Diagnostic {
    let written: Vec<&str> = steps.iter().map(|n| n.text.as_str()).collect();
    let written = written.join(".");
    Diagnostic::error(
        "E-CANNOT-INFER",
        format!("can't tell which record `.{written}` is a field of"),
    )
    .with_label(span, "the record this field belongs to isn't known here")
    .with_kind(Kind::CannotInfer)
    .with_note(format!(
        "say which record it is a field of with an annotation, as in `(.{written}: FieldOf \
         Parcel Text)`, or pass it where the record is known"
    ))
}

/// The note for a function written where `expected` isn't a function
/// type, when a field value is what the code is reaching for; `None`
/// where fields have nothing to do with it (the library's `FieldOf` isn't
/// loaded, or neither the type nor the code is about one).
pub(crate) fn not_function_note(cx: &Ctx, expr: &Expr, expected: &Value) -> Result<Option<String>> {
    let Some((Global::Data(field_of), _)) = cx.e.scope.get("Std.FieldOf") else {
        return Ok(None);
    };
    let Expr::Lam(params, body, _) = expr else {
        return Ok(None);
    };
    let wants_field =
        matches!(force(&cx.g(), expected.clone())?, Value::Data(d, _) if d == field_of);
    let section = params.len() == 1 && params[0].text == SECTION;
    Ok(match (wants_field, section) {
        (true, true) => Some(
            "a field is expected here, written as the fields to read and nothing else, \
             `.owner` or `.weight.grams`: no operators or arguments"
                .to_string(),
        ),
        (true, false) => {
            let read = (params.len() == 1)
                .then(|| reads_of(body, &params[0].text))
                .flatten();
            Some(match read {
                Some(names) => format!(
                    "a field is expected here, and it is written as a section: `.{}`",
                    names.join(".")
                ),
                None => "a field is expected here, and it is written as a section of the \
                         fields to read, `.owner` or `.weight.grams`, not as a function"
                    .to_string(),
            })
        }
        // `.owner.is x` where no field is expected: the section is a
        // function of a record, so `.owner` isn't the field there.
        (false, true) => call_on_read(body).map(|(read, call)| {
            format!(
                "if `.{read}` is meant as the field itself: a field stands alone, where a \
                 `FieldOf` is expected, and what is done with it is written beside it, as in \
                 `{call} (.{read}) …`, not after it"
            )
        }),
        (false, false) => None,
    })
}

/// The note where a function and a field value are compared: a section is a
/// field only where one is expected as it is written, and is the function
/// that reads it everywhere else, also where nothing said yet what was
/// expected (`Builder.of (.weight)`). `None` for any other two types.
pub(crate) fn function_and_field_note(cx: &Ctx, expected: &Value, found: &Value) -> Option<String> {
    let Some((Global::Data(field_of), _)) = cx.e.scope.get("Std.FieldOf") else {
        return None;
    };
    let g = cx.g();
    let (expected, found) = (
        force(&g, expected.clone()).ok()?,
        force(&g, found.clone()).ok()?,
    );
    let field = match (&expected, &found) {
        (Value::Pi(_, Icit::Explicit, ..), field @ Value::Data(d, _))
        | (field @ Value::Data(d, _), Value::Pi(_, Icit::Explicit, ..))
            if *d == field_of =>
        {
            field
        }
        _ => return None,
    };
    Some(format!(
        "a section such as `.owner` is a field only where a `FieldOf` is already expected, and \
         otherwise the function that reads it: to pass the field, write its type with it, \
         `(.owner: {})`",
        cx.show(field)
    ))
}

/// The fields `param.a.b` reads, if `body` is only that.
fn reads_of<'a>(body: &'a Expr, param: &str) -> Option<Vec<&'a str>> {
    let mut names = Vec::new();
    let mut e = body;
    loop {
        match e {
            Expr::Field(of, name, _) => {
                names.push(name.text.as_str());
                e = of;
            }
            Expr::Var(v) if v.text == param && !names.is_empty() => {
                names.reverse();
                return Some(names);
            }
            _ => return None,
        }
    }
}

/// For a section's body `.a.b.call args`, the fields read (`a.b`) and the
/// name called on them.
fn call_on_read(body: &Expr) -> Option<(String, &str)> {
    let mut e = body;
    while let Expr::App(f, _) = e {
        e = f;
    }
    if std::ptr::eq(e, body) {
        return None;
    }
    let Expr::Field(of, call, _) = e else {
        return None;
    };
    let read = reads_of(of, SECTION)?;
    Some((read.join("."), call.text.as_str()))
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
    let shown = cx.show(record);
    let refused = |message: String, label: String| {
        Diagnostic::error("E-NOT-A-FIELD", message).with_label(name.span, label)
    };
    let d = match &forced {
        Value::Data(d, _) if g.data(*d).new_type() => {
            return Err(refused(
                format!("`.{}` can't be a field value", name.text),
                format!("`{shown}` is a `new` type, which wraps one value and has no fields"),
            )
            .with_note(
                "only a record's own field is a field value: a type declared with braces, \
                 `type Parcel = { owner: Text }`",
            ));
        }
        Value::Data(d, _) if g.data(*d).record() => *d,
        _ => {
            if let Value::Data(d, _) = &forced
                && cx
                    .e
                    .scope
                    .get(&format!("{}.{}", cx.e.data_key(*d), name.text))
                    .is_some()
            {
                return Err(function_not_field(name, &shown));
            }
            let what = match &forced {
                Value::Neutral(Head::Var(..), _) => "a type variable",
                Value::Data(..) => "a type with constructors",
                _ => "not a record",
            };
            return Err(refused(
                format!("`.{}` can't be a field here", name.text),
                format!("a field of `{shown}` is expected, which is {what}"),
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
        if cx.e.scope.get(&key).is_some() {
            return Err(function_not_field(name, &shown).with_note(fields_note(ctor, &shown)));
        }
        let mut error = refused(
            format!("`{shown}` has no field `{}`", name.text),
            "a field is expected here".to_string(),
        );
        let near = (0..ctor.fields.len())
            .filter(|k| crate::records::described_field(ctor, *k))
            .map(|k| &*ctor.fields[k].0)
            .map(|f| (crate::scope::edit_distance(f, &name.text), f))
            .filter(|(distance, f)| *distance <= 2 && *distance < f.len())
            .min_by_key(|(distance, _)| *distance);
        if let Some((_, best)) = near {
            error = error
                .with_note(format!("did you mean `{best}`?"))
                .with_replacement(best);
        }
        return Err(error.with_note(fields_note(ctor, &shown)));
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
    let place = (0..position)
        .filter(|k| crate::records::described_field(ctor, *k))
        .count();
    Ok(Found {
        place,
        eta: data.eta(),
    })
}

/// `name` is a function in the namespace of the type shown as `shown`.
fn function_not_field(name: &Name, shown: &str) -> Diagnostic {
    Diagnostic::error(
        "E-NOT-A-FIELD",
        format!("`{}` is a function of `{shown}`, not a field", name.text),
    )
    .with_label(name.span, "a field is expected here")
    .with_note(format!(
        "a field value names something the record stores; `.{}` computes its answer",
        name.text
    ))
}

/// The note listing the fields of the record shown as `shown` that can be
/// field values.
fn fields_note(ctor: &stitchwort_core::globals::Ctor, shown: &str) -> String {
    let fields: Vec<String> = (0..ctor.fields.len())
        .filter(|k| crate::records::described_field(ctor, *k))
        .map(|k| format!("`{}`", ctor.fields[k].0))
        .collect();
    format!(
        "the fields of `{shown}`: {}",
        if fields.is_empty() {
            "none".to_string()
        } else {
            fields.join(", ")
        }
    )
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
            (self.name("genuine"), self.var(STAMP)),
        ];
        Expr::Record {
            base: None,
            fields,
            span: self.span,
        }
    }
}
