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
use stitchwort_core::{DataId, DefId, Icit, ProofMark, Term, Value};
use stitchwort_syntax::ast::{
    Alt, Expr, MatchKind, Mode, Name, NodeId, Pattern, SECTION, Scrutinee,
};
use stitchwort_syntax::{Diagnostic, Kind, Span};

use crate::check::{Arg, Ctx, Result, check, infer, insert};
use crate::lint::strip_brackets;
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
        // Which record this step reads isn't known yet: the whole section
        // waits for it, as one checked against a function from an unknown
        // type does. `.total.jobs` waits so when the type of `total` is
        // the parameter of a record still being inferred.
        if let Some(term) = crate::dot::queue_section_with(cx, expr, &of, expected, |_, _| {
            record_unknown(&steps, i, span)
        })? {
            return Ok(Some(term));
        }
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

/// A field section of `steps` where nothing ever says which record the step
/// at `unknown` reads: the section's own, or for a later step the record
/// that the field before it holds.
fn record_unknown(steps: &[&Name], unknown: usize, span: Span) -> Diagnostic {
    let join = |steps: &[&Name]| {
        let written: Vec<&str> = steps.iter().map(|n| n.text.as_str()).collect();
        written.join(".")
    };
    if unknown > 0 {
        let (before, step) = (join(&steps[..unknown]), &steps[unknown].text);
        return Diagnostic::error(
            "E-CANNOT-INFER",
            format!("can't tell which record `.{step}` is a field of"),
        )
        .with_label(
            steps[unknown].span,
            format!("the type of the field `{before}` isn't known here"),
        )
        .with_kind(Kind::CannotInfer)
        .with_note(format!(
            "say what `{before}` holds where it is made: give that value a name and a type, or \
             annotate the record written for it, as in `({{ grams }}: Weight)`"
        ));
    }
    let written = join(steps);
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

/// The note for a section that only reads fields, `.id`, where the value
/// expected is one that a function makes of a field, as `Sql.the .id` is:
/// the call to write. Where the type is still unknown but an instance is
/// waited for at it (`g` in `[auto rest: Sql.GroupKey g row k]`), the types
/// its interface has instances for are the ones expected. `None` where no
/// function makes such a value.
///
/// Only for an error's words: each call is checked, and undone.
#[inline(never)]
pub(crate) fn wrapped_field_note(
    cx: &mut Ctx,
    expr: &Expr,
    expected: &Value,
) -> Result<Option<String>> {
    let Some((Global::Data(field_of), _)) = cx.e.scope.get("Std.FieldOf") else {
        return Ok(None);
    };
    let Expr::Lam(_, body, _) = expr else {
        return Ok(None);
    };
    let Some(steps) = expr.section_name().and_then(|_| steps(body)) else {
        return Ok(None);
    };
    let mut calls = Vec::new();
    match force(&cx.g(), expected.clone())? {
        Value::Data(d, _) if d != field_of => {
            calls = makers_of(cx, expr, expected, field_of)?;
        }
        Value::Neutral(Head::Meta(unknown), _) => {
            for (goal, instance) in instances_waited_for(cx, unknown)? {
                let snapshot = crate::undo::Snapshot::take(cx);
                let found = calls_for_instance(cx, expr, expected, field_of, &goal, instance);
                snapshot.restore(cx);
                match found {
                    Ok(found) => calls.extend(found),
                    Err(e) if crate::undo::fatal(&e) => return Err(e),
                    Err(_) => {}
                }
            }
        }
        _ => {}
    }
    Ok(calls_note(&calls, &steps))
}

/// The note that says to write one of `calls`, the functions that make what
/// is wanted, of the field `steps` reads. `None` if there are none.
fn calls_note(calls: &[String], steps: &[&Name]) -> Option<String> {
    if calls.is_empty() {
        return None;
    }
    let field: String = steps.iter().map(|step| format!(".{}", step.text)).collect();
    let calls: Vec<String> = (calls.iter())
        .map(|call| format!("`{call} {field}`"))
        .collect();
    Some(format!(
        "for the field's value here, write {}",
        crate::opaque::join_and(&calls, "or")
    ))
}

/// Remembers the section `section`, inferred as a function of type `ty`, if
/// it only reads fields and what it reads them of isn't known yet: for
/// [`instance_note`].
pub(crate) fn note_read(cx: &Ctx, section: &Expr, ty: &Value) -> Result<()> {
    let Expr::Lam(_, body, _) = section else {
        return Ok(());
    };
    if steps(body).is_none() {
        return Ok(());
    }
    if let Some(m) = parameter_unknown(cx, ty)?
        && let Some(parameter) = cx.e.attempt.parameter_metas.borrow_mut().get_mut(&m)
    {
        parameter.section = Some(Rc::new(section.clone()));
    }
    Ok(())
}

/// The unknown that the parameter's type of the function type `ty` is.
fn parameter_unknown(cx: &Ctx, ty: &Value) -> Result<Option<usize>> {
    let g = cx.g();
    let Value::Pi(_, Icit::Explicit, dom, ..) = force(&g, ty.clone())? else {
        return Ok(None);
    };
    Ok(match force(&g, (*dom).clone())? {
        Value::Neutral(Head::Meta(m), _) => Some(m),
        _ => None,
    })
}

/// The most instances of an interface [`instance_note`] looks through: one
/// with more, as `Show` is, is for any type, so its instances don't say what
/// a field was meant as.
const INSTANCES_TRIED: usize = 8;

/// `e`, that there is no instance for `goal`, whose first argument is a
/// function: where that is a section that only reads fields, as the middle
/// key of `(Sql.the .room, .id, Sql.the .size)` is, the error points at it
/// and says the call that makes of the field a value there is an instance
/// for.
#[cold]
#[inline(never)]
pub(crate) fn instance_note(cx: &mut Ctx, goal: &Value, e: Diagnostic) -> Diagnostic {
    if cx.e.decl.only_tested.get() > 0 {
        return e;
    }
    match read_for_instance(cx, goal) {
        Ok(Some((at, note))) => {
            (e.with_label(at, "this is a function that reads the field")).with_note(note)
        }
        _ => e,
    }
}

fn read_for_instance(cx: &mut Ctx, goal: &Value) -> Result<Option<(Span, String)>> {
    let Some((Global::Data(field_of), _)) = cx.e.scope.get("Std.FieldOf") else {
        return Ok(None);
    };
    let Value::Data(interface, args) = goal else {
        return Ok(None);
    };
    let Some(m) = parameter_unknown(cx, &args[0])? else {
        return Ok(None);
    };
    let section = (cx.e.attempt.parameter_metas.borrow().get(&m)).and_then(|p| p.section.clone());
    let Some(section) = section else {
        return Ok(None);
    };
    let Expr::Lam(_, body, _) = &*section else {
        return Ok(None);
    };
    let instances: Vec<DefId> = (cx.e.tables.instances.iter())
        .filter(|((i, _), info)| {
            i == interface && info.valid && crate::auto::visible(cx.e, info.def)
        })
        .map(|(_, info)| info.def)
        .take(INSTANCES_TRIED + 1)
        .collect();
    if instances.len() > INSTANCES_TRIED {
        return Ok(None);
    }
    let mut calls = Vec::new();
    for instance in instances {
        let snapshot = crate::undo::Snapshot::take(cx);
        let found = (|| {
            let made = cx.fresh_meta();
            let made = cx.eval(&made)?;
            let mut wanted = args.to_vec();
            wanted[0] = made.clone();
            let wanted = Value::Data(*interface, wanted.into());
            calls_for_instance(cx, &section, &made, field_of, &wanted, instance)
        })();
        snapshot.restore(cx);
        match found {
            Ok(found) => calls.extend(found),
            Err(e) if crate::undo::fatal(&e) => return Err(e),
            Err(_) => {}
        }
    }
    let steps = steps(body).unwrap_or_default();
    Ok(calls_note(&calls, &steps).map(|note| (section.span(), note)))
}

/// The instances of the interface each obligation waits at `unknown` for,
/// with the obligation's goal.
fn instances_waited_for(cx: &Ctx, unknown: usize) -> Result<Vec<(Value, DefId)>> {
    let g = cx.g();
    let obligations = cx.e.attempt.obligations.borrow().clone();
    let mut found = Vec::new();
    for ob in obligations {
        let Some((interface, at)) = crate::interfaces::interface_goal(cx.e, &ob.goal)? else {
            continue;
        };
        if !matches!(force(&g, at)?, Value::Neutral(Head::Meta(m), _) if m == unknown) {
            continue;
        }
        for ((i, _), info) in cx.e.tables.instances.iter() {
            if *i == interface && info.valid && crate::auto::visible(cx.e, info.def) {
                found.push((ob.goal.clone(), info.def));
            }
        }
    }
    Ok(found)
}

/// [`makers_of`] for `expected`, still unknown, once `goal` is what
/// `instance` gives. The caller undoes it.
fn calls_for_instance(
    cx: &mut Ctx,
    expr: &Expr,
    expected: &Value,
    field_of: DataId,
    goal: &Value,
    instance: DefId,
) -> Result<Vec<String>> {
    let ty = cx.g().def(instance).ty_value().clone();
    let (_, ty) = insert(cx, Term::Def(instance), ty)?;
    if !cx.unify(goal, &ty)? {
        return Ok(Vec::new());
    }
    makers_of(cx, expr, expected, field_of)
}

/// The functions that make a value of type `expected` of the field that the
/// section `expr` is, and need nothing else: their names.
fn makers_of(cx: &mut Ctx, expr: &Expr, expected: &Value, field_of: DataId) -> Result<Vec<String>> {
    let Value::Data(d, _) = force(&cx.g(), expected.clone())? else {
        return Ok(Vec::new());
    };
    // Read without recording: it only words the error.
    let makers: Vec<(String, String)> = {
        let g = cx.g();
        crate::reads::unrecorded_unless(false, g.env, || {
            (g.env.def_ids())
                .filter(|id| {
                    let def = g.def(*id);
                    !def.proof()
                        && !def.path().contains('%')
                        && makes_of_field(def.ty(), d, field_of)
                        && crate::auto::visible(cx.e, *id)
                })
                .map(|id| (g.def(id).path().to_string(), g.def(id).name().to_string()))
                .collect()
        })
    };
    let mut calls = Vec::new();
    for (path, name) in makers {
        let called = Expr::Var(Name {
            text: path,
            span: expr.span(),
        });
        let call = Expr::App(Box::new(called), Box::new(expr.clone()));
        let snapshot = crate::undo::Snapshot::take(cx);
        let made = Elaborator::unnoted_in(cx, |cx| check(cx, &call, expected));
        snapshot.restore(cx);
        match made {
            Ok(_) => calls.push(name),
            Err(e) if crate::undo::fatal(&e) => return Err(e),
            Err(_) => {}
        }
    }
    Ok(calls)
}

/// Whether `ty` is that of a function from a field, and nothing else that is
/// given or looked for, to the data type `d`.
fn makes_of_field(ty: &Term, d: DataId, field_of: DataId) -> bool {
    let mut takes_field = false;
    let mut rest = ty.strip_loc();
    while let Term::Pi(_, icit, dom, cod, _) = rest {
        match icit {
            Icit::Implicit => {}
            Icit::Explicit
                if !takes_field
                    && matches!(dom.strip_loc(), Term::Data(of, _) if *of == field_of) =>
            {
                takes_field = true;
            }
            _ => return false,
        }
        rest = cod.strip_loc();
    }
    takes_field && matches!(rest, Term::Data(made, _) if *made == d)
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
                        after: None,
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

/// The error `e` of a call of the definition `called` with `args`, after
/// `before` explicit arguments given earlier, or a better one where `e` is
/// at a field section that never had a chance: the record it is a field of
/// is a type parameter of the call, and an argument before it, of a data
/// type that names that parameter, is only part-made, so the parameter
/// became the function that argument still is. In `keyed shape (.id)`,
/// with a column missing from the shape, `row` is
/// `(done: Bool) → Job`, and it is the shape that is wrong, not `.id`.
///
/// Only for an error that is reported anyway: the argument's type is
/// inferred again, and undone.
#[inline(never)]
pub(crate) fn part_made_argument(
    cx: &mut Ctx,
    called: DefId,
    before: usize,
    args: &[Arg],
    e: Diagnostic,
) -> Diagnostic {
    match find_part_made(cx, called, before, args, &e) {
        Ok(Some(better)) => better,
        _ => e,
    }
}

fn find_part_made(
    cx: &mut Ctx,
    called: DefId,
    before: usize,
    args: &[Arg],
    e: &Diagnostic,
) -> Result<Option<Diagnostic>> {
    let Some(at) = e.labels.first().map(|l| l.span) else {
        return Ok(None);
    };
    let Some((Global::Data(field_of), _)) = cx.e.scope.get("Std.FieldOf") else {
        return Ok(None);
    };
    let written: Vec<Option<&Expr>> = (args.iter())
        .filter_map(|arg| match arg {
            Arg::Explicit(e) | Arg::NamedExplicit(_, e) => Some(Some(*e)),
            Arg::Piped(_) | Arg::Default(_) => Some(None),
            Arg::Named(..) => None,
        })
        .collect();
    let section = written.iter().position(|arg| {
        matches!(arg, Some(e @ Expr::Lam(..)) if {
            let span = e.span();
            span.file == at.file && span.start <= at.start && at.end <= span.end
        })
    });
    let Some(section) = section else {
        return Ok(None);
    };
    let signature = Signature::of(cx.g().def(called).ty());
    let given = signature.explicit.get(before..).unwrap_or_default();
    let Some(record) = (given.get(section)).and_then(|p| match p.ty.strip_loc() {
        Term::Data(d, params) if *d == field_of => bare(params.first()?, p.depth),
        _ => None,
    }) else {
        return Ok(None);
    };
    let field = at;
    // Whether `d`, the type of an argument, names the record at `params`.
    let places_of = |parameter: &Parameter| match parameter.ty.strip_loc() {
        Term::Data(d, params) if *d != field_of => {
            let places: Vec<usize> = (0..params.len())
                .filter(|k| bare(&params[*k], parameter.depth) == Some(record))
                .collect();
            (!places.is_empty()).then_some((*d, places))
        }
        _ => None,
    };
    for (parameter, arg) in given.iter().zip(&written).take(section) {
        let (Some((d, places)), Some(arg)) = (places_of(parameter), arg) else {
            continue;
        };
        if let Some((_, waits)) = waits_of(cx, arg, Some((d, &places)))? {
            return Ok(Some(part_made(
                cx,
                called,
                (parameter, arg),
                (d, field_of),
                field,
                &waits,
            )));
        }
    }
    // One given in brackets, `[columns := shape |> .columns]`, is checked
    // before the others wherever it is written. What is part-made there may
    // be the value that is piped into its last function.
    for arg in args {
        let Arg::Named(name, arg) = arg else {
            continue;
        };
        let parameter = signature.named.iter().find(|p| *p.name == *name.text);
        let Some((parameter, (d, places))) = parameter.and_then(|p| Some((p, places_of(p)?)))
        else {
            continue;
        };
        let Some(whole) = waits_of(cx, arg, Some((d, &places)))? else {
            continue;
        };
        let piped = match arg {
            Expr::Pipe(value, _) | Expr::Field(value, ..) => {
                let waits = waits_of(cx, value, None).ok().flatten();
                waits.map(|found| (&**value, found))
            }
            _ => None,
        };
        let (part, (d, waits)) = piped.unwrap_or((arg, whole));
        return Ok(Some(part_made(
            cx,
            called,
            (parameter, part),
            (d, field_of),
            field,
            &waits,
        )));
    }
    Ok(None)
}

/// What the argument `arg` still takes, and its data type: `wanted`, with a
/// function at one of those places, or without it any type, at any place.
/// The argument's type is inferred again, and undone.
fn waits_of(
    cx: &mut Ctx,
    arg: &Expr,
    wanted: Option<(DataId, &[usize])>,
) -> Result<Option<(DataId, Waits)>> {
    let snapshot = crate::undo::Snapshot::take(cx);
    let waits = infer(cx, arg)
        .and_then(|(term, ty)| insert(cx, term, ty))
        .and_then(|(_, ty)| still_takes(cx, wanted, ty));
    snapshot.restore(cx);
    waits
}

/// What an argument that is only part-made still takes: each value's name,
/// if it has one, and type, and the argument's whole type.
struct Waits {
    values: Vec<(Option<String>, String)>,
    ty: String,
}

/// What a value of type `ty` still takes before it is done, where `ty` is
/// the data type `wanted` names with a function type at one of its places.
fn still_takes(
    cx: &mut Ctx,
    wanted: Option<(DataId, &[usize])>,
    ty: Value,
) -> Result<Option<(DataId, Waits)>> {
    let shown = cx.show(&ty);
    let Value::Data(found, params) = force(&cx.g(), ty)? else {
        return Ok(None);
    };
    let places: Vec<usize> = match wanted {
        Some((d, _)) if found != d => return Ok(None),
        Some((_, places)) => places.to_vec(),
        None => (0..params.len()).collect(),
    };
    for place in &places {
        let mark = cx.mark();
        let mut values = Vec::new();
        let mut rest = force(&cx.g(), params[*place].clone())?;
        while let Value::Pi(x, icit, dom, cod, _) = rest {
            if icit == Icit::Explicit {
                let name = (&*x != "_").then(|| x.to_string());
                values.push((name, cx.show(&dom)));
            }
            cx.bind_hidden(x, (*dom).clone());
            let var = cx.last_var();
            rest = force(&cx.g(), cod.apply(&cx.g(), var)?)?;
        }
        cx.reset(mark);
        if !values.is_empty() {
            return Ok(Some((found, Waits { values, ty: shown })));
        }
    }
    Ok(None)
}

/// A value made in steps, `Path.of (team limit => { team, limit }) |> .hole
/// .team (…) |> .query .limit (…)`: a call of `maker` with a lambda, then
/// steps that each may name a field.
struct Steps<'a> {
    maker: &'a Expr,
    /// The lambda's parameters.
    params: Vec<&'a str>,
    /// The field each step names, the last word of `.weight.grams`.
    fields: Vec<&'a str>,
}

impl<'a> Steps<'a> {
    /// The steps `expr` is written in, or `None` if it isn't such a value.
    fn of(expr: &'a Expr) -> Option<Steps<'a>> {
        let mut fields = Vec::new();
        let mut e = strip_brackets(expr);
        loop {
            let (step, before) = match e {
                Expr::Pipe(value, f) => (&**f, &**value),
                // `value.step (.field)`, the same with dots.
                _ => match spine_of(e).0 {
                    Expr::Field(value, ..) if reads_of(value, SECTION).is_none() => (e, &**value),
                    _ => break,
                },
            };
            // `Path.of f` is a name with a dot in it, not a step.
            if let Expr::Var(_) = strip_brackets(before) {
                break;
            }
            let call = match step {
                Expr::Lam(params, body, _) if params.len() == 1 && params[0].text == SECTION => {
                    &**body
                }
                _ => step,
            };
            fields.extend(spine_of(call).1.into_iter().filter_map(|arg| {
                let Expr::Lam(params, body, _) = strip_brackets(arg) else {
                    return None;
                };
                let section = params.len() == 1 && params[0].text == SECTION;
                section.then(|| steps(body)?.last().map(|name| name.text.as_str()))?
            }));
            e = strip_brackets(before);
        }
        let (maker, args) = spine_of(e);
        let [make] = args[..] else {
            return None;
        };
        let mut params = Vec::new();
        let mut make = strip_brackets(make);
        loop {
            make = match make {
                Expr::Lam(names, body, _) => {
                    params.extend(names.iter().map(|name| name.text.as_str()));
                    body
                }
                Expr::TypedLam(name, Mode::Explicit, _, body, _) => {
                    params.push(name.text.as_str());
                    body
                }
                _ => break,
            };
        }
        fields.reverse();
        Some(Steps {
            maker,
            params,
            fields,
        })
    }

    /// The parameters no step names, where the names tell: every field named
    /// is a parameter's name, once.
    fn left_out(&self) -> Option<Vec<&'a str>> {
        let twice = |names: &[&str]| (1..names.len()).any(|i| names[i..].contains(&names[i - 1]));
        if self.fields.is_empty()
            || twice(&self.params)
            || twice(&self.fields)
            || !self.fields.iter().all(|field| self.params.contains(field))
        {
            return None;
        }
        let left: Vec<&str> = (self.params.iter().copied())
            .filter(|param| !self.fields.contains(param))
            .collect();
        (!left.is_empty()).then_some(left)
    }

    /// Why the type names other parameters than those left out.
    fn order_note(&self) -> String {
        let to = match self.maker {
            Expr::Var(name) => format!(" given to `{}`", name.text),
            _ => String::new(),
        };
        format!(
            "the function{to} is given its values in the order of its parameters, {}, whatever \
             the steps name, so the type shows the last as still to come",
            quoted(&self.params)
        )
    }
}

/// An application's head and its arguments, without the elaborator's
/// reading of named ones.
fn spine_of(expr: &Expr) -> (&Expr, Vec<&Expr>) {
    let mut args = Vec::new();
    let mut head = expr;
    while let Expr::App(f, arg) = head {
        args.push(&**arg);
        head = f;
    }
    args.reverse();
    (head, args)
}

/// The names quoted, `` `a`, `b` and `c` ``.
fn quoted(names: &[&str]) -> String {
    let names: Vec<String> = names.iter().map(|name| format!("`{name}`")).collect();
    crate::opaque::join_and(&names, "and")
}

/// `e`, the error that the whole of `expr` isn't of the type expected, said
/// better where `expr` is made in steps and one is missing. The steps give
/// the function its values in order, so its type shows the *last*
/// parameters as still to come, whichever step was left out; which one it
/// was is told by the fields the steps name.
///
/// Only the words change, and only where the value is seen to wait for as
/// many values as there are parameters that no step names.
#[inline(never)]
pub(crate) fn step_left_out(cx: &mut Ctx, expr: &Expr, mut e: Diagnostic) -> Diagnostic {
    if crate::undo::fatal(&e)
        || e.labels
            .first()
            .is_none_or(|label| label.span != expr.span())
    {
        return e;
    }
    let Some(made) = Steps::of(expr) else {
        return e;
    };
    let Some(left) = made.left_out() else {
        return e;
    };
    let waits = match waits_of(cx, expr, None) {
        Ok(Some((_, waits))) if waits.values.len() == left.len() => waits,
        _ => return e,
    };
    e.message = format!("no step gives {}", quoted(&left));
    let last: Option<Vec<&str>> = waits
        .values
        .iter()
        .map(|(name, _)| name.as_deref())
        .collect();
    if last.is_some_and(|last| last != left) {
        e = e.with_note(made.order_note());
    }
    e
}

/// The error at the argument for `parameter`, written `arg`, of a call of
/// `called`: it still takes `waits`, and the section at `field` needs
/// the record it would be when done.
fn part_made(
    cx: &Ctx,
    called: DefId,
    (parameter, arg): (&Parameter, &Expr),
    (d, field_of): (DataId, DataId),
    field: Span,
    waits: &Waits,
) -> Diagnostic {
    let named = &*parameter.name != "_";
    let subject = match named {
        true => format!("`{}`", parameter.name),
        false => "this argument".to_string(),
    };
    let values: Vec<String> = (waits.values.iter())
        .map(|(name, ty)| match name {
            Some(name) => format!("`{name}: {ty}`"),
            None => crate::a_type(ty),
        })
        .collect();
    // The parameters no step names, where they aren't those the type shows.
    let made = Steps::of(arg);
    let left = made
        .as_ref()
        .and_then(Steps::left_out)
        .filter(|left| left.len() == waits.values.len());
    let known = left.is_some();
    let last = waits.values.iter().map(|(name, _)| name.as_deref());
    let earlier = made
        .as_ref()
        .zip(left)
        .filter(|(_, left)| !last.eq(left.iter().map(|name| Some(*name))));
    let error = Diagnostic::error(
        "E-NOT-A-FIELD",
        match &earlier {
            Some((_, left)) => format!("{subject} isn't given {}", quoted(left)),
            None => format!(
                "{subject} still waits for {}",
                crate::opaque::join_and(&values, "and")
            ),
        },
    )
    .with_label(
        arg.span(),
        format!(
            "this has type `{}`: a function where `{}` needs a record",
            waits.ty,
            cx.g().def(called).name()
        ),
    )
    .with_label(field, "the record this is a field of");
    let Some(step) = step_of(cx, d, field_of) else {
        return error;
    };
    if let Some((made, left)) = earlier {
        let steps: Vec<String> = (left.iter())
            .map(|name| format!("`|> .{step} (.{name})`"))
            .collect();
        return error.with_note(format!(
            "add {}, in its place: {}",
            crate::opaque::join_and(&steps, "and"),
            made.order_note()
        ));
    }
    let steps: Option<Vec<String>> = (waits.values.iter())
        .map(|(name, _)| Some(format!("|> .{step} (.{})", name.as_ref()?)))
        .collect();
    let mut note = format!("`.{step}` gives it the next value");
    if let Some(steps) = steps {
        note += &format!(
            ": add `{}`, or the field that value is read from",
            steps.join(" ")
        );
    }
    if !known {
        note +=
            ". Values are given in the function's order, so the one left out may be an earlier one";
    }
    error.with_note(note)
}

/// The function that gives a part-made value of the data type `d` its next
/// value from a field, as `Sql.Shape.with` does: in `d`'s namespace, from
/// `d … (a → f) …` and a `FieldOf _ a` to `d … f …`. `None` unless there is
/// exactly one.
fn step_of(cx: &Ctx, d: DataId, field_of: DataId) -> Option<String> {
    let g = cx.g();
    let space = g.data(d).path();
    let gives_next = |ty: &Term| -> Option<bool> {
        let signature = Signature::of(ty);
        let [whole, field] = &signature.explicit[..] else {
            return None;
        };
        let Term::Data(from, before) = whole.ty.strip_loc() else {
            return None;
        };
        let Term::Data(to, after) = signature.result.strip_loc() else {
            return None;
        };
        let Term::Data(third, of) = field.ty.strip_loc() else {
            return None;
        };
        if (*from, *to, *third) != (d, d, field_of) {
            return None;
        }
        let mut stepped = false;
        for (before, after) in before.iter().zip(after) {
            let after = bare(after, signature.depth)?;
            match before.strip_loc() {
                Term::Pi(_, Icit::Explicit, a, f, _) if !stepped => {
                    stepped = bare(a, whole.depth)? == bare(of.get(1)?, field.depth)?
                        && bare(f, whole.depth + 1)? == after;
                    if !stepped {
                        return None;
                    }
                }
                _ if bare(before, whole.depth)? == after => {}
                _ => return None,
            }
        }
        Some(stepped)
    };
    // Read without recording: it only words the error.
    crate::reads::unrecorded_unless(false, g.env, || {
        let mut found = g.env.def_ids().filter_map(|id| {
            let def = g.def(id);
            let (parent, last) = def.path().rsplit_once('.')?;
            let ours = parent == &**space && !last.contains('%') && !def.proof();
            (ours && gives_next(def.ty()) == Some(true)).then(|| last.to_string())
        });
        found.next().filter(|_| found.next().is_none())
    })
}

/// An explicit parameter of a definition: its name, and its type under
/// `depth` binders.
struct Parameter {
    name: stitchwort_core::Name,
    ty: Rc<Term>,
    depth: usize,
}

/// A definition's type as written: its explicit parameters, those given in
/// brackets, and its result under `depth` binders.
struct Signature {
    named: Vec<Parameter>,
    explicit: Vec<Parameter>,
    result: Rc<Term>,
    depth: usize,
}

impl Signature {
    fn of(ty: &Term) -> Signature {
        let (mut explicit, mut named) = (Vec::new(), Vec::new());
        let mut depth = 0;
        let mut result = Rc::new(ty.clone());
        while let Term::Pi(name, icit, dom, cod, _) = result.strip_loc() {
            let parameter = Parameter {
                name: name.clone(),
                ty: dom.clone(),
                depth,
            };
            match icit {
                Icit::Explicit => explicit.push(parameter),
                _ => named.push(parameter),
            }
            let next = cod.clone();
            depth += 1;
            result = next;
        }
        Signature {
            named,
            explicit,
            result,
            depth,
        }
    }
}

/// The binder, counted from the outermost, that `term` under `depth`
/// binders is, if it is a variable and nothing else.
fn bare(term: &Term, depth: usize) -> Option<usize> {
    match term.strip_loc() {
        Term::Var(ix) => depth.checked_sub(1 + ix),
        _ => None,
    }
}
