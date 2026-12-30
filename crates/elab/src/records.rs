//! Declared records (docs/proposals/records.md, stage 1). A record
//! `type Person = { name : Text, age : Nat }` is a data type with one
//! constructor, `Person.%mk` (which source can't write), and a field for each of the record's, so the
//! kernel needs nothing new. The elaborator adds:
//!
//! - a projection per field, `Person.name : Person -> Text`, generated as an
//!   ordinary case-tree definition, which `p.name` calls;
//! - literals `{ name = …, age = … }`, checked against an expected record
//!   type, and updates `{ p | age = … }`;
//! - record patterns `{ name, age = a, .. }`, resolved by the type of what
//!   they match;
//! - a derived `DecEq` instance, for `==`, when one can be built for the
//!   whole record (`derive.rs`);
//! - decision procedures for proof fields, which extracted JS runs to
//!   establish them for decoded input (§11.3).
//!
//! Names generated here contain a `.`, which source can't write (`Person.name`
//! in source is field access on `Person`), so they never clash with the
//! user's.

use std::borrow::Cow;
use std::rc::Rc;
use stitchwort_core::Ev;

use crate::derive::Derivation;
use crate::kernel;
use stitchwort_core::collections::HashSet;
use stitchwort_core::pretty::Declaration;
use stitchwort_core::registry::Builtin;
use stitchwort_core::value::{eval, force, unused};
use stitchwort_core::{DataId, DefId, Icit, Name, Sort, Term, Value};
use stitchwort_syntax::ast::{self, Expr, Pattern};
use stitchwort_syntax::{Diagnostic, Kind, Span};

use crate::abstract_types::Use;
use crate::check::{CtorArg, Ctx, check, infer, insert};
use crate::{CtorPattern, Elaborator, Result, auto, error};

impl Elaborator {
    /// The error for looking inside record `d` (`doing` to it: "read a field
    /// of", "match on", "build", "update") while its declaration is still
    /// being checked, or `None` once it is finished. Until every type
    /// declared together with it is accepted, the kernel gives it no
    /// constructor (`define_data_group`), so there is no field to read and
    /// nothing to build: a type's own fields, and those of the types defined
    /// with it, can only name it.
    pub(crate) fn unfinished_record(
        &self,
        d: DataId,
        span: Span,
        doing: &str,
    ) -> Option<Diagnostic> {
        let data = self.kernel.data(d);
        if !data.record() || !data.ctors().is_empty() {
            return None;
        }
        let name = data.name();
        let module = &self.unit.module;
        let owner = module.item.map(|item| &module.items[item].name);
        let place = match owner {
            Some(owner) if **owner == **name => "its own declaration".to_string(),
            Some(owner) => {
                format!("the declaration of `{owner}`, which is defined together with it")
            }
            None => "a declaration it is defined together with".to_string(),
        };
        Some(
            Diagnostic::error(
                "E-MUTUAL-CONSTRUCTOR",
                format!("can't {doing} `{name}` in {place}"),
            )
            .with_label(span, format!("`{name}` isn't finished here"))
            .with_note(format!(
                "the fields of data types defined together can mention the types, like \
                 `{name}`, but not what is inside their values: `{name}` has no fields until \
                 all of them are finished"
            ))
            .with_note(format!(
                "state this after the types instead: declare them without it, then a type \
                 that holds the value beside the fact, as in `type Checked = {{ value: \
                 {name}, fact: … }}`"
            )),
        )
    }
}

/// What the elaborator knows about a record type, beyond its data type.
pub(crate) struct RecordInfo {
    /// The generated projection for each field, in declaration order, or
    /// `None` where there can't be one: a data field of a `Prop` record
    /// (taking data out of a proof isn't allowed), or a field whose type
    /// mentions such a field.
    pub projections: Vec<Option<DefId>>,
}

impl Elaborator {
    /// After record `d` is admitted: its projections, and `==` if it can be
    /// derived.
    pub(crate) fn after_record(&mut self, d: DataId, interface: bool) -> Result<()> {
        let projections = self.projections(d, interface)?;
        self.tables
            .records
            .insert(&self.session.owners, d, RecordInfo { projections });
        if interface {
            let projections = self.tables.records[&d]
                .projections
                .iter()
                .map(|p| p.expect("an interface is in `Type`"))
                .collect();
            self.after_interface(d, projections)?;
        }
        let new_type = self.kernel.data(d).new_type();
        // The order of a type with one data field is stated with its `ext`
        // (`derive_ord.rs`).
        let one_data_field = || {
            let g = self.kernel.ev();
            let fields = self.kernel.data(d).ctors()[0].fields.len();
            (0..fields)
                .filter(|&i| !is_proof_field(&g, d, 0, i))
                .count()
                == 1
        };
        let ext_first = new_type || !interface && one_data_field();
        if self.is_abstract(d) {
            return self.unnoted(|e| {
                e.no_derived_instances(d);
                e.derived(d, "its nested helpers", None, |e| e.derive_nested(d))?;
                if !interface {
                    e.derived(d, "its `ext`", None, |e| e.derive_record_ext(d))?;
                }
                Ok(())
            });
        }
        self.unnoted(|e| {
            if ext_first {
                e.derived(d, "its `ext`", None, |e| e.derive_record_ext(d))?;
            }
            e.derived(d, "`==`", Some(Derivation::Eq), |e| e.derive_data_eq(d))?;
            e.derived(d, "`${…}`", Some(Derivation::Show), |e| {
                e.derive_data_show(d)
            })?;
            e.derived(d, "`<`", Some(Derivation::Ord), |e| e.derive_data_ord(d))?;
            e.derived(d, "its finiteness", None, |e| e.derive_data_finite(d))?;
            e.derived(d, "its nested helpers", None, |e| e.derive_nested(d))?;
            if !interface {
                e.derived(d, "its isomorphism", None, |e| e.derive_iso(d))?;
            }
            if !interface && !new_type {
                if !ext_first {
                    e.derived(d, "its `ext`", None, |e| e.derive_record_ext(d))?;
                }
                e.derived(d, "its decision procedure", None, |e| {
                    e.derive_record_decidable(d)
                })?;
            }
            Ok(())
        })
    }

    /// The generated projection of each field of record `d`, in
    /// declaration order, or `None` where there can't be one: its
    /// shared-field accessors (`shared.rs`), of which a record is the
    /// one-constructor case. For an interface, they're `R.%field`, out of
    /// the way of its methods (`interfaces.rs`).
    fn projections(&mut self, d: DataId, interface: bool) -> Result<Vec<Option<DefId>>> {
        let made = self.accessors(d, if interface { "%" } else { "" })?;
        Ok(self.kernel.data(d).ctors()[0]
            .fields
            .iter()
            .map(|(f, _)| made.get(f).copied())
            .collect())
    }

    /// Finds a decision procedure for each proof field of each record that
    /// values of `ty` contain, for extracted JS to run on decoded input
    /// (docs/proposals/records.md §11.3), unless it already has one. `what`
    /// names the export, for the error when a proof field has none.
    pub(crate) fn record_validators(
        &mut self,
        ty: &Value,
        what: &str,
        span: Span,
        seen: &mut HashSet<DataId>,
    ) -> Result<()> {
        let mut pending = vec![ty.clone()];
        while let Some(ty) = pending.pop() {
            let Value::Data(d, args) = force(&self.ev(), ty)? else {
                continue;
            };
            pending.extend(args);
            // The library's `Map` is no record to decode field by field: a
            // `Map Text V` crosses as an object, built by `Map.fromList`, and
            // any other map is refused by the extractor, saying so.
            if self.kernel.env.registry().loaded_data(Builtin::Map) == Some(d) {
                continue;
            }
            if !seen.insert(d) {
                continue;
            }
            let data = self.kernel.data(d);
            let (np, ctors) = (data.params().len(), data.ctors().len());
            for c in 0..ctors {
                // The parameters and fields, as variables, and their types.
                let mut env: Vec<Value> = Vec::new();
                let mut types: Vec<Value> = Vec::new();
                for k in 0..np {
                    let param_ty = &self.kernel.data(d).params()[k].1;
                    types.push(eval(&self.ev(), &env, param_ty)?);
                    env.push(Value::var_unmarked(k));
                }
                let fields = self.kernel.data(d).ctors()[c].fields.len();
                for i in 0..fields {
                    let data = self.kernel.data(d);
                    let ctor = &data.ctors()[c];
                    let ty = eval(&self.ev(), &env, &ctor.fields[i].1)?;
                    let erased = ctor.field_erased[i];
                    let missing = data.record()
                        && ctor.field_sorts[i] == Sort::Prop
                        && !data
                            .validators()
                            .iter()
                            .any(|v| v.ctor == c && v.field == i);
                    if missing {
                        self.field_validator(d, c, i, &env, &types, what, span)?;
                    } else if !erased {
                        pending.push(ty.clone());
                    }
                    types.push(ty);
                    env.push(Value::var_unmarked(env.len()));
                }
            }
        }
        Ok(())
    }

    /// Finds and adds the decision procedure for proof field `i` of
    /// constructor `c` of record `d`, whose context (parameters and earlier
    /// fields) is `env` with types `types`.
    #[allow(clippy::too_many_arguments)]
    fn field_validator(
        &mut self,
        d: DataId,
        c: usize,
        i: usize,
        env: &[Value],
        types: &[Value],
        what: &str,
        span: Span,
    ) -> Result<()> {
        let Some(decidable) = self.kernel.env.registry().data(Builtin::Decidable) else {
            return Ok(());
        };
        let data = self.kernel.data(d);
        let (record, field) = (data.name().clone(), data.ctors()[c].fields[i].0.clone());
        let mut names: Vec<Name> = data.params().iter().map(|(x, _)| x.clone()).collect();
        names.extend(data.ctors()[c].fields[..i].iter().map(|(x, _)| x.clone()));
        let field_ty = data.ctors()[c].fields[i].1.clone();
        self.clear_metas();
        let shown = stitchwort_core::pretty::term(&self.ev(), &names, &field_ty);
        let mut cx = Ctx::from_parts(self, env.to_vec(), types.to_vec(), names, span);
        let prop = cx.eval(&field_ty)?;
        let decision = auto::decide(&mut cx, &prop, 0).map_err(|e| {
            if crate::undo::fatal(&e) {
                return e;
            }
            Diagnostic::error("E-EXPORT", format!("`{what}` can't be exported"))
                .with_label(
                    span,
                    format!(
                        "`{record}`'s proof field `{field}` (`{shown}`) can't be checked at runtime"
                    ),
                )
                .with_note(
                    "a record passed in from JavaScript has no proofs: each proof field needs a \
                     decision procedure (an `instance` returning `Decidable …`), defined before the \
                     export, to establish it",
                )
        })?;
        let decision = self.finish(&decision, env.len())?;
        self.clear_metas();
        kernel::add_field_validator(&mut self.kernel, d, c, i, decidable, &decision)
    }

    /// The constructor pattern a record pattern stands for, matching a value
    /// of type `ty` (if known): each field's pattern in declaration order,
    /// with `_` for those left out by `..`. `after` is the constructor that
    /// the braces are written after, if any.
    pub(crate) fn record_pattern<'a>(
        &self,
        after: Option<&ast::Name>,
        fields: &'a [(ast::Name, Pattern)],
        rest: bool,
        span: Span,
        ty: Option<&Value>,
    ) -> Result<CtorPattern<'a>> {
        let g = &self.ev();
        // On a test fact, the record its test reads as
        // (docs/proposals/bool-as-proposition.md §6.1).
        let read = match ty {
            Some(t) => Some(crate::reading::read_type(g, self, t)?.unwrap_or_else(|| t.clone())),
            None => None,
        };
        let d = match read.map(|t| force(g, t)).transpose()? {
            Some(Value::Data(d, _)) if g.data(d).record() => {
                if let Some(e) = self.unfinished_record(d, span, "match on a") {
                    return Err(e);
                }
                d
            }
            Some(Value::Data(d, _)) => {
                let e = error(
                    "E-NOT-A-RECORD",
                    span,
                    format!(
                        "this is a record pattern, but it matches {} `{}`, which isn't a record",
                        crate::article(g.data(d).name()),
                        g.data(d).name()
                    ),
                );
                let e = match after.map(|name| (name, self.ctor_named(&name.text, name.span))) {
                    Some((name, Ok((d, c)))) => {
                        e.with_note(self.pattern_braces_note(d, c, fields, name.span))
                    }
                    _ => e,
                };
                let waiting = match ty {
                    Some(t) => crate::reading::waiting_note(g, self, t)?,
                    None => None,
                };
                return Err(match waiting {
                    Some(note) => e.with_note(note),
                    None => e,
                });
            }
            _ => {
                if let Some(t) = ty
                    && let Some(p) = crate::reading::pending_of_type(g, self, t)?
                {
                    return Err(crate::reading::pending_error(self, span, p));
                }
                let e = error(
                    "E-CANNOT-INFER",
                    span,
                    "can't tell which record type this pattern matches",
                )
                .with_kind(Kind::CannotInfer)
                .with_note(
                    "a record pattern needs the type of what it matches to be known: a \
                     parameter's type from the signature, or a field's from the constructor \
                     around it",
                );
                return Err(match ty {
                    Some(ty) => crate::matching::note_of_failed(self, ty, e),
                    None => e,
                });
            }
        };
        let ctor = &g.data(d).ctors()[0];
        check_field_names(self, d, fields.iter().map(|(n, _)| n))?;
        fields.iter().for_each(|(n, _)| self.note_field(d, n));
        let mut args = Vec::new();
        for (field, _) in &ctor.fields {
            match fields.iter().find(|(n, _)| *n.text == **field) {
                Some((_, p)) => args.push(Cow::Borrowed(p)),
                None if rest => args.push(Cow::Owned(Pattern::Wildcard(span))),
                None => {
                    return Err(error(
                        "E-RECORD-FIELD",
                        span,
                        format!("this pattern doesn't match field `{field}`"),
                    )
                    .with_note("add it, or end the pattern with `..` to ignore the other fields"));
                }
            }
        }
        Ok(CtorPattern {
            data: d,
            ctor: 0,
            args,
            span,
        })
    }

    /// `C { f = p, g, .. }` (docs/proposals/variant-fields.md §4): the
    /// positional pattern for constructor `c` of `d`, with the pattern given
    /// for each explicit field named, `_` for those left out (with `..`).
    /// Implicit fields are left to `ctor_pattern_args`, which fills them
    /// with `_` as for a positional pattern. `ty` is the type of what the
    /// pattern matches, if known: only for the notes about a record
    /// argument.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn ctor_fields_pattern<'a>(
        &self,
        d: DataId,
        c: usize,
        written: &ast::Name,
        fields: &'a [(ast::Name, Pattern)],
        rest: bool,
        span: Span,
        ty: Option<&Value>,
    ) -> Result<CtorPattern<'a>> {
        let g = &self.ev();
        let ctor = &g.data(d).ctors()[c];
        let explicit: Vec<usize> = (0..ctor.fields.len())
            .filter(|&i| !ctor.implicit.get(i).copied().unwrap_or(false))
            .collect();
        let argument = self.record_argument(d, c, &explicit, ty)?;
        let held = self.held_data(d, c, &explicit, ty)?;
        let mut seen: Vec<&ast::Name> = Vec::new();
        for (name, _) in fields {
            if !explicit.iter().any(|&i| *ctor.fields[i].0 == *name.text) {
                let names: Vec<&ast::Name> = fields.iter().map(|(n, _)| n).collect();
                return Err(self.unknown_ctor_field(d, c, &explicit, name, &names, held, "match"));
            }
            if let Some(first) = seen.iter().find(|s| s.text == name.text) {
                return Err(error(
                    "E-RECORD-FIELD",
                    name.span,
                    format!("field `{}` is given twice", name.text),
                )
                .with_label(first.span, "first given here"));
            }
            seen.push(name);
        }
        fields
            .iter()
            .for_each(|(n, _)| self.note_ctor_field(written.span, n));
        let mut args = Vec::new();
        for &i in &explicit {
            let field = &ctor.fields[i].0;
            match fields.iter().find(|(n, _)| *n.text == **field) {
                Some((_, p)) => args.push(Cow::Borrowed(p)),
                None if rest => args.push(Cow::Owned(Pattern::Wildcard(span))),
                None => {
                    return Err(error(
                        "E-RECORD-FIELD",
                        span,
                        format!(
                            "this pattern doesn't match `{}`'s field `{field}`",
                            ctor.name
                        ),
                    )
                    .with_note("add it, or end the pattern with `..` to ignore the other fields"));
                }
            }
        }
        // `Some { value = n, .. }` where `Some` holds a record that has a
        // field `value` too: legal, and names `Some`'s own field, but easily
        // meant as the record's (variant-fields.md §12.3).
        if let Some(r) = argument
            && !fields.is_empty()
            && fields.iter().all(|(n, _)| record_has(g, r, &n.text))
        {
            let field = &ctor.fields[explicit[0]].0;
            let mut warnings = self.attempt.lambda_warnings.borrow_mut();
            if !warnings
                .iter()
                .any(|w| w.labels.first().is_some_and(|l| l.span == span))
            {
                warnings.push(
                    Diagnostic::warning(
                        "W-RECORD-ARGUMENT",
                        format!(
                            "this names `{}`'s own field `{field}`, not a field of the record it holds",
                            ctor.name
                        ),
                    )
                    .with_label(span, format!("matches `{}`'s field `{field}`", ctor.name))
                    .with_note(format!(
                        "`{}`'s field holds the record type `{}`, which has fields of these names; to match \
                         those, write `{} ({{ … }})`; to keep this meaning, write `{} p`",
                        ctor.name,
                        g.data(r).name(),
                        written.text,
                        written.text
                    )),
                );
            }
        }
        Ok(CtorPattern {
            data: d,
            ctor: c,
            args,
            span,
        })
    }

    /// The record type of constructor `c`'s one explicit field, if it has
    /// exactly one and its type (where the pattern's type `ty` is known) is
    /// a record.
    fn record_argument(
        &self,
        d: DataId,
        c: usize,
        explicit: &[usize],
        ty: Option<&Value>,
    ) -> Result<Option<DataId>> {
        Ok(self
            .held_data(d, c, explicit, ty)?
            .filter(|&r| self.kernel.data(r).record()))
    }

    /// The data type of constructor `c`'s one explicit field, if it has
    /// exactly one, its type (where the pattern's type `ty` is known) is a
    /// data type, and that has one constructor.
    fn held_data(
        &self,
        d: DataId,
        c: usize,
        explicit: &[usize],
        ty: Option<&Value>,
    ) -> Result<Option<DataId>> {
        let g = &self.ev();
        let [only] = explicit else {
            return Ok(None);
        };
        let types = self.field_types(ty, d, c, 0)?;
        let Some(Some(field_ty)) = types.get(*only) else {
            return Ok(None);
        };
        Ok(match force(g, field_ty.clone())? {
            Value::Data(r, _) if g.data(r).ctors().len() == 1 => Some(r),
            _ => None,
        })
    }

    /// `C { f = … }` where `C` has no explicit field `f`. `names` are all
    /// the names given; `verb` says what the braces do (`match`, `build`).
    #[allow(clippy::too_many_arguments)]
    fn unknown_ctor_field(
        &self,
        d: DataId,
        c: usize,
        explicit: &[usize],
        name: &ast::Name,
        names: &[&ast::Name],
        argument: Option<DataId>,
        verb: &str,
    ) -> Diagnostic {
        let g = &self.ev();
        let ctor = &g.data(d).ctors()[c];
        if ctor.fields.iter().any(|(f, _)| **f == *name.text) {
            return error(
                "E-UNKNOWN-FIELD",
                name.span,
                format!("`{}` is an implicit field of `{}`", name.text, ctor.name),
            )
            .with_unknown_field()
            .with_note(format!(
                "braces name explicit fields only; {verb} an implicit one positionally, \
                 `{} [{} := {}] …`",
                ctor.name,
                name.text,
                if verb == "match" { "p" } else { "e" }
            ));
        }
        let listed: Vec<String> = explicit
            .iter()
            .map(|&i| format!("`{}`", ctor.fields[i].0))
            .collect();
        let told = self.ctor_told(d, c);
        let mut e = error(
            "E-UNKNOWN-FIELD",
            name.span,
            format!("`{told}` has no field `{}`", name.text),
        )
        .with_unknown_field()
        .with_note(if listed.is_empty() {
            format!("`{told}` has no fields")
        } else {
            format!("`{told}`'s fields are {}", listed.join(", "))
        });
        if let Some(r) = argument
            && names.iter().all(|n| record_has(g, r, &n.text))
        {
            let braces = if g.data(r).record() {
                "({ … })".to_string()
            } else {
                format!("({} {{ … }})", g.data(r).ctors()[0].name)
            };
            e = e.with_note(format!(
                "`{1}` is declared with its fields in braces, so braces after it name its own \
                 fields; to {verb} the `{0}` it holds, write `{1} {braces}`",
                g.data(r).name(),
                ctor.name
            ));
        }
        e
    }
}

impl Elaborator {
    /// The note for a pattern `C { … }` that doesn't fit, where `C`,
    /// constructor `c` of `d`, is declared with brackets: what the braces
    /// mean, and the pattern for `C`'s own fields if they name those.
    pub(crate) fn pattern_braces_note(
        &self,
        d: DataId,
        c: usize,
        fields: &[(ast::Name, Pattern)],
        span: Span,
    ) -> String {
        let told = self.ctor_told(d, c);
        let ctor = &self.kernel.data(d).ctors()[c];
        let own: Vec<&str> = (0..ctor.fields.len())
            .filter(|&i| !ctor.implicit.get(i).copied().unwrap_or(false))
            .map(|i| &*ctor.fields[i].0)
            .collect();
        let note = format!(
            "`{told}` is declared with its fields in brackets, so braces after it are a record \
             pattern for its first field, and don't name its own"
        );
        if fields.is_empty() || !fields.iter().all(|(n, _)| own.contains(&&*n.text)) {
            return note;
        }
        let patterns = (own.iter())
            .map(
                |field| match fields.iter().find(|(n, _)| n.text == *field) {
                    Some((_, pattern)) => pattern.clone(),
                    None => Pattern::Wildcard(span),
                },
            )
            .collect();
        let name = ast::Name {
            text: told.clone(),
            span,
        };
        format!(
            "{note}: write `{}`, or declare it `| {told} {{ … }}`",
            Pattern::Ctor(name, patterns, span).shown()
        )
    }
}

/// How `argument`, an update `{ r | … }` that `of` is applied to, updates `r`
/// itself, where `r` is a variable of type `of`: `r`, the update as it is
/// written, and whether each field it gives is one every constructor has. `None` for any
/// other argument.
fn own_update(cx: &Ctx, of: DataId, argument: &Expr) -> Option<(String, String, bool)> {
    let Expr::Record {
        base: Some(base),
        fields,
        ..
    } = argument
    else {
        return None;
    };
    // Only a variable's type is known without elaborating it again.
    let Expr::Var(updated) = &**base else {
        return None;
    };
    let ty = cx.types[cx.lookup(&updated.text)?].clone();
    if !matches!(force(&cx.g(), ty), Ok(Value::Data(d, _)) if d == of) {
        return None;
    }
    let given: Vec<String> = (fields.iter())
        .map(|(field, _)| format!("{} = …", field.text))
        .collect();
    let shared = cx.e.shared_fields(of).is_ok_and(|all| {
        (fields.iter()).all(|(n, _)| all.shared.iter().any(|(f, _)| **f == *n.text))
    });
    let updated = updated.text.to_string();
    let update = format!("{{ {updated} | {} }}", given.join(", "));
    Some((updated, update, shared))
}

/// The note for `Meeting { meeting | … }`, a record type applied to an update
/// of a value of it.
#[cold]
pub(crate) fn type_update_note(cx: &Ctx, function: &Term, argument: &Expr) -> Option<String> {
    let Term::Data(d, _) = function.strip_loc() else {
        return None;
    };
    if !cx.g().data(*d).record() {
        return None;
    }
    let (_, update, _) = own_update(cx, *d, argument)?;
    let name = cx.e.declared_told(Declaration::Data(*d));
    Some(format!(
        "`{name}` is a type, not a function: an update is written without it, `{update}`"
    ))
}

/// `e`, an error of constructor `c` of `d` applied to `args`, with how to write
/// the update where that is `C { r | … }` with `r` of `d` itself and the fields
/// of `C` declared in braces.
#[cold]
pub(crate) fn explain_ctor_update(
    cx: &Ctx,
    (d, c): (DataId, usize),
    args: &[CtorArg],
    e: Diagnostic,
) -> Diagnostic {
    let [
        CtorArg::Pos(
            argument @ Expr::Record {
                base: Some(base),
                span,
                ..
            },
        ),
    ] = args
    else {
        return e;
    };
    // About the call, its record or the value updated, not about a field's
    // new value or a name in it.
    let about_update = e.kind != Kind::UnknownName
        && (e.primary_span()).is_some_and(|at| at.end == span.end || at == base.span());
    if !about_update || !cx.g().data(d).ctors()[c].braced {
        return e;
    }
    let Some((updated, update, shared)) = own_update(cx, d, argument) else {
        return e;
    };
    let name = cx.e.ctor_told(d, c);
    let instead = match shared {
        true => format!("write `{update}`, without `{name}`"),
        false => format!(
            "`{{ {updated} | … }}`, without `{name}`, updates a field that every constructor \
             has; for another, take `{updated}` apart with a `match`"
        ),
    };
    e.with_note(format!(
        "`{name}` is declared with its fields in braces, so braces after it name its \
         fields and can't update a value: {instead}"
    ))
}

/// A note for braces after a constructor declared with brackets that look
/// like they were meant to name its fields.
pub(crate) struct ArgumentHint {
    /// The braces, and the constructor with them.
    record: Span,
    call: Span,
    note: String,
    /// The first explicit field's type, if it is a data type that is not a
    /// record: the braces can't be that, so they can't be an argument for it.
    first: Option<String>,
}

impl ArgumentHint {
    /// `e`, with the note if it is about the record the braces make.
    pub(crate) fn apply(&self, e: Diagnostic) -> Diagnostic {
        let about_record = (e.is_unknown_field()
            || matches!(
                e.code,
                "E-NOT-A-RECORD" | "E-TYPE-MISMATCH" | "E-CANNOT-INFER"
            ))
            && e.labels
                .first()
                .is_some_and(|l| l.span == self.record || l.span == self.call);
        if about_record {
            e.with_note(self.note.clone())
        } else {
            e
        }
    }
}

/// The hint for braces `record` after `written` if every name in them is one
/// of `written`'s explicit fields: it is declared with brackets, so they are
/// its first argument, not its fields.
fn argument_hint(
    cx: &Ctx,
    written: &ast::Name,
    fields: &[(ast::Name, Expr)],
    record: &Expr,
    call: Span,
) -> Option<ArgumentHint> {
    let (d, c) = cx.e.ctor_named(&written.text, written.span).ok()?;
    let g = cx.g();
    let ctor = &g.data(d).ctors()[c];
    let explicit: Vec<&str> = (0..ctor.fields.len())
        .filter(|&i| !ctor.implicit.get(i).copied().unwrap_or(false))
        .map(|i| &*ctor.fields[i].0)
        .collect();
    if fields.is_empty() || !fields.iter().all(|(n, _)| explicit.contains(&&*n.text)) {
        return None;
    }
    // A `new` type renamed by an import is written by that name.
    let name = match cx.e.new_type_alone(&written.text) {
        Some(_) => &*written.text,
        None => &*ctor.name,
    };
    let given: Vec<String> = fields
        .iter()
        .map(|(n, _)| format!("({} := …)", n.text))
        .collect();
    let first = ctor
        .fields
        .iter()
        .enumerate()
        .find(|(i, _)| !ctor.implicit.get(*i).copied().unwrap_or(false))
        .and_then(|(_, (_, ty))| match ty.strip_loc() {
            stitchwort_core::Term::Data(dd, _) if !g.data(*dd).record() => {
                Some(g.data(*dd).name().to_string())
            }
            _ => None,
        });
    Some(ArgumentHint {
        first,
        record: record.span(),
        call,
        note: format!(
            "`{name}` is declared with its fields in brackets, so braces after it are its \
             first argument, not its fields; to give fields by name, write `{name} {}`, or \
             declare it `| {name} {{ … }}`",
            given.join(" ")
        ),
    })
}

/// What braces right after an uppercase name are.
enum Braces {
    /// The fields of constructor `c` of `d`, declared with its fields in
    /// braces.
    Fields(DataId, usize),
    /// A record literal, the argument of what the name is: a constructor
    /// declared with brackets, or a function.
    Argument(Expr),
}

/// Which `{ f = e, … }` after `written` is, by how `written` is declared
/// (docs/proposals/brace-syntax-review.md §5, option D): never by the field
/// names or the types.
fn braces(
    cx: &Ctx,
    written: &ast::Name,
    base: Option<&Expr>,
    fields: &[(ast::Name, Expr)],
    span: Span,
) -> Result<Braces> {
    match cx.e.ctor_named(&written.text, written.span) {
        Ok((d, c)) if cx.g().data(d).ctors()[c].braced => Ok(Braces::Fields(d, c)),
        Ok(_) => Ok(Braces::Argument(braces_record(written, base, fields, span))),
        Err(e) if e.kind == Kind::NotAConstructor => {
            not_a_ctor(cx, written, e)?;
            Ok(Braces::Argument(braces_record(written, base, fields, span)))
        }
        Err(e) => Err(e),
    }
}

/// The braces written after `written` as a record literal, or an update of
/// `base`.
fn braces_record(
    written: &ast::Name,
    base: Option<&Expr>,
    fields: &[(ast::Name, Expr)],
    span: Span,
) -> Expr {
    Expr::Record {
        base: base.map(|b| Box::new(b.clone())),
        fields: fields.to_vec(),
        span: Span {
            start: written.span.end + 1,
            ..span
        },
    }
}

/// The error for braces after constructor `written`, declared with its
/// fields in braces, where they can't name its fields: as an argument
/// (`f C { … }`), or at the head of an application with more arguments
/// (`C { … } x`). An update argument `f C { r | … }` gets its own note:
/// braces after `C` never update, and `({ r | … })` without `C` does.
fn braced_ctor_error(
    written: &ast::Name,
    base: Option<&Expr>,
    span: Span,
    argument: bool,
) -> Diagnostic {
    let name = &written.text;
    if let Some(base) = base {
        error(
            "E-PARSE",
            span,
            format!("braces after `{name}` as an argument need brackets"),
        )
        .with_note(format!(
            "`{name}` is declared with its fields in braces, so braces after it name its \
             fields and can't update a value: to pass the updated value, write `({{ {} | … }})`, \
             without `{name}`",
            crate::queue::syntax(base)
        ))
    } else if argument {
        error(
            "E-PARSE",
            span,
            format!("braces after `{name}` as an argument need brackets"),
        )
        .with_note(format!(
            "`{name}` is declared with its fields in braces, so braces after it name its \
             fields: write `({name} {{ … }})` to build {} by its fields, or `{name} ({{ … }})` \
             to pass a record",
            crate::a_type(name)
        ))
    } else {
        error(
            "E-PARSE",
            span,
            format!("braces after `{name}` name its fields, and take no further arguments"),
        )
        .with_note(format!(
            "`{name}` is declared with its fields in braces; to pass a record as its first \
             argument, write it in brackets: `{name} ({{ … }}) …`"
        ))
    }
}

/// An update argument `C { r | … }` read on its own, outside the
/// application [`brace_arguments`] spells it out in: as it reads anywhere
/// but an argument, `C` applied to the updated record.
pub(crate) fn ctor_update(expr: &Expr) -> Expr {
    let Expr::CtorFields {
        ctor,
        base,
        fields,
        span,
        ..
    } = expr
    else {
        unreachable!("only a `C {{ … }}` is an update after a constructor")
    };
    let record = braces_record(ctor, base.as_deref(), fields, *span);
    Expr::App(Box::new(Expr::Var(ctor.clone())), Box::new(record))
}

/// The application `expr` with each `C { … }` in it that is a record
/// argument spelt out, as `C ({ … })` is: at its head, `C { … } x`, or as an
/// argument, `f C { … }` or `f C { r | … }` (where `f` takes `C`, then the
/// record). `None` if there is none. A `C` declared with its fields in
/// braces is refused there, as a literal or an update
/// (docs/proposals/brace-syntax-review.md §5, D2483).
pub(crate) fn brace_arguments(cx: &Ctx, expr: &Expr) -> Result<Option<Expr>> {
    let Expr::App(f, a) = expr else {
        return Ok(None);
    };
    cx.g().machine.budget.nesting("elaborator")?;
    let f2 = brace_arguments(cx, f)?;
    let arg = match &**a {
        Expr::CtorFields {
            ctor,
            base,
            fields,
            span,
            argument: true,
        } => Some(match braces(cx, ctor, base.as_deref(), fields, *span)? {
            Braces::Fields(..) => {
                return Err(braced_ctor_error(ctor, base.as_deref(), *span, true));
            }
            Braces::Argument(record) => (Expr::Var(ctor.clone()), record),
        }),
        _ => None,
    };
    let head = match (&**f, &f2) {
        (
            Expr::CtorFields {
                ctor,
                base,
                fields,
                span,
                argument: false,
            },
            None,
        ) => Some(match braces(cx, ctor, base.as_deref(), fields, *span)? {
            Braces::Fields(..) => {
                return Err(braced_ctor_error(ctor, base.as_deref(), *span, false));
            }
            Braces::Argument(record) => {
                Expr::App(Box::new(Expr::Var(ctor.clone())), Box::new(record))
            }
        }),
        _ => f2,
    };
    if head.is_none() && arg.is_none() {
        return Ok(None);
    }
    let f = Box::new(head.unwrap_or_else(|| (**f).clone()));
    Ok(Some(match arg {
        None => Expr::App(f, a.clone()),
        Some((ctor, record)) => Expr::App(Box::new(Expr::App(f, Box::new(ctor))), Box::new(record)),
    }))
}

/// A constructor and the fields a call of it with named arguments gives.
pub(crate) type NamedCall = (DataId, usize, Vec<(ast::Name, Expr)>);

/// `C (f := e) …`: constructor `C` applied with some explicit fields by
/// name, and every explicit field it leaves out having a default
/// (docs/proposals/brace-syntax-review.md §5, D2485); or `C e …` applied by
/// position to its first explicit fields, the rest all having defaults
/// (SW-1662, D3997). The constructor, and
/// the fields as `C { f = e, … }` would give them: the positional arguments
/// fill the fields without defaults that are not named, in order. `None` if
/// the call is anything else, which is elaborated as any application.
pub(crate) fn named_ctor_call(cx: &Ctx, expr: &Expr) -> Result<Option<NamedCall>> {
    use crate::check::{Arg, spine};
    let (Expr::Var(head), args) = spine(expr) else {
        return Ok(None);
    };
    if !head.text.starts_with(|ch: char| ch.is_uppercase())
        || args.is_empty()
        || !args
            .iter()
            .all(|a| matches!(a, Arg::Explicit(_) | Arg::NamedExplicit(..)))
        || cx.lookup(&head.text).is_some()
    {
        return Ok(None);
    }
    // Every call of a capitalised name gets here (`J`, a type's function),
    // so a name that is nothing is turned down before `ctor_named` builds
    // the unknown-name error for it: that error scans the file's renamed
    // imports, which a component's read list records as a scan of every
    // declaration (SW-6476).
    if matches!(cx.e.resolve(&head.text), crate::scope::Resolved::Missing) {
        return Ok(None);
    }
    let Ok((d, c)) = cx.e.ctor_named(&head.text, head.span) else {
        return Ok(None);
    };
    let g = cx.g();
    let ctor = &g.data(d).ctors()[c];
    let explicit: Vec<usize> = (0..ctor.fields.len())
        .filter(|&i| !ctor.implicit.get(i).copied().unwrap_or(false))
        .collect();
    // A call whose arguments are all named may also leave out proof fields,
    // found from the facts as `C { … }` finds them (SW-6982); positional
    // arguments fill the fields in order, so one can't be left out between
    // them.
    let all_named = args.iter().all(|a| matches!(a, Arg::NamedExplicit(..)));
    let proof_left_out = |i: usize| all_named && is_proof_field(&g, d, c, i);
    if explicit
        .iter()
        .all(|&i| cx.e.field_default(d, c, i).is_none() && !proof_left_out(i))
    {
        return Ok(None);
    }
    let mut fields: Vec<(ast::Name, Expr)> = Vec::new();
    for arg in &args {
        if let Arg::NamedExplicit(name, value) = arg {
            if !explicit.iter().any(|&i| *ctor.fields[i].0 == *name.text) {
                return Ok(None);
            }
            fields.push(((*name).clone(), (*value).clone()));
        }
    }
    let named: Vec<String> = fields.iter().map(|(n, _)| n.text.to_string()).collect();
    let mut unnamed = explicit.iter().filter(|&&i| {
        cx.e.field_default(d, c, i).is_none() && !named.iter().any(|n| **n == *ctor.fields[i].0)
    });
    let all_positional = !args.iter().any(|a| matches!(a, Arg::NamedExplicit(..)));
    for (k, arg) in args.iter().enumerate() {
        if let Arg::Explicit(value) = arg {
            let Some(&i) = unnamed.next() else {
                return Ok(None);
            };
            // Without names, the arguments fill the first explicit fields in
            // order, defaulted ones included (`Circle 1 "c"`): a default is
            // only filled at the end, so that a call is never read
            // differently from the positional application it was.
            if all_positional && explicit[k] != i {
                return Ok(None);
            }
            fields.push((
                ast::Name {
                    text: ctor.fields[i].0.to_string(),
                    span: value.span(),
                },
                (*value).clone(),
            ));
        }
    }
    let left_out = |i: &usize| !fields.iter().any(|(n, _)| *n.text == *ctor.fields[*i].0);
    if explicit
        .iter()
        .filter(|i| left_out(i))
        .any(|&i| cx.e.field_default(d, c, i).is_none() && !proof_left_out(i))
        || !explicit.iter().any(left_out)
    {
        return Ok(None);
    }
    Ok(Some((d, c, fields)))
}

/// `C { f = e, … }` in an expression: for a `C` declared with its fields
/// in braces (docs/proposals/variant-fields.md §4.5), the positional
/// application `C e₁ … eₙ`, the explicit fields' values in declaration
/// order, which is then elaborated as if written so (the same term, so the
/// same hash). For any other `C` the braces are a record passed to it,
/// `C ({ … })`. As for a record literal, every explicit field is given once;
/// implicit fields are left to unification, as in a positional application.
/// `expected`, where known, only adds a note when the names are those of the
/// record a one-field constructor holds. Fields with defaults may be left
/// out (docs/proposals/named-arguments.md §5.1).
pub(crate) fn ctor_fields(
    cx: &mut Ctx,
    written: &ast::Name,
    fields: &[(ast::Name, Expr)],
    span: Span,
    expected: Option<&Value>,
) -> Result<Construction> {
    let (d, c) = match braces(cx, written, None, fields, span)? {
        Braces::Fields(d, c) => (d, c),
        Braces::Argument(record) => {
            let hint = argument_hint(cx, written, fields, &record, span);
            if let Some(hint) = &hint
                && let Some(first) = &hint.first
            {
                return Err(Diagnostic::error(
                    "E-NOT-A-RECORD",
                    format!(
                        "braces after `{}` are its first argument, {}, not its fields",
                        written.text,
                        crate::a_type(first)
                    ),
                )
                .with_label(hint.record, "this record is not a field's value")
                .with_note(hint.note.clone()));
            }
            return Ok(Construction::Argument(
                Expr::App(Box::new(Expr::Var(written.clone())), Box::new(record)),
                hint,
            ));
        }
    };
    let g = cx.g();
    let ctor = &g.data(d).ctors()[c];
    let explicit: Vec<usize> = (0..ctor.fields.len())
        .filter(|&i| !ctor.implicit.get(i).copied().unwrap_or(false))
        .collect();
    let mut seen: Vec<&ast::Name> = Vec::new();
    for (name, _) in fields {
        if !explicit.iter().any(|&i| *ctor.fields[i].0 == *name.text) {
            let held = cx.e.held_data(d, c, &explicit, expected)?;
            let names: Vec<&ast::Name> = fields.iter().map(|(n, _)| n).collect();
            return Err(cx
                .e
                .unknown_ctor_field(d, c, &explicit, name, &names, held, "build"));
        }
        if let Some(first) = seen.iter().find(|s| s.text == name.text) {
            return Err(error(
                "E-RECORD-FIELD",
                name.span,
                format!("field `{}` is given twice", name.text),
            )
            .with_label(first.span, "first given here"));
        }
        seen.push(name);
    }
    let left_out = |i: &usize| !fields.iter().any(|(n, _)| *n.text == *ctor.fields[*i].0);
    let missing: Vec<usize> = explicit
        .iter()
        .copied()
        .filter(|i| left_out(i) && cx.e.field_default(d, c, *i).is_none())
        .collect();
    // Proof fields left out are looked for (`defaults::ctor_with_defaults`);
    // any other field left out is today's error, naming every field missing.
    if missing.iter().any(|&i| !is_proof_field(&g, d, c, i)) {
        let missing: Vec<String> = missing
            .iter()
            .map(|&i| format!("`{}`", ctor.fields[i].0))
            .collect();
        let defaulted = cx.e.defaulted_fields(d, c);
        let mut error = Diagnostic::error(
            "E-RECORD-FIELD",
            format!(
                "this `{}` is missing {}",
                cx.e.ctor_told(d, c),
                missing.join(", ")
            ),
        )
        .with_label(
            span,
            if defaulted.is_empty() {
                "every explicit field must be given"
            } else {
                "every explicit field without a default value must be given"
            },
        );
        if let Some(note) = crate::defaults::defaulted_note(&defaulted) {
            error = error.with_note(note);
        }
        return Err(error);
    }
    if explicit.iter().any(left_out) {
        fields
            .iter()
            .for_each(|(n, _)| cx.e.note_ctor_field(written.span, n));
        return Ok(Construction::Defaults(d, c));
    }
    let mut positional = Expr::Var(written.clone());
    for &i in &explicit {
        let field = &ctor.fields[i].0;
        let (_, value) = fields
            .iter()
            .find(|(n, _)| *n.text == **field)
            .expect("every field is given");
        positional = Expr::App(Box::new(positional), Box::new(value.clone()));
    }
    // After `ctor_named` noted the constructor, so the field names find it.
    fields
        .iter()
        .for_each(|(n, _)| cx.e.note_ctor_field(written.span, n));
    Ok(Construction::Positional(positional))
}

/// What a named construction `C { f = e, … }` is elaborated as.
pub(crate) enum Construction {
    /// The positional application, every explicit field given.
    Positional(Expr),
    /// `C` applied to the braces as a record, with what to add to the error
    /// if the record turns out not to be what `C` takes.
    Argument(Expr, Option<ArgumentHint>),
    /// Constructor `c` of `d`, leaving out fields that have defaults
    /// (`defaults::ctor_with_defaults`).
    Defaults(DataId, usize),
}

/// `T { … }` where `T` isn't a constructor. A type or a function keeps the
/// braces' old meaning, a record literal as its argument: `AtR { q = … }`
/// in a type indexed by a record. A record type's own name is refused,
/// `e`, with a note: its literal is written without the name.
fn not_a_ctor(cx: &Ctx, written: &ast::Name, e: Diagnostic) -> Result<()> {
    if matches!(
        cx.e.resolve_exact(written),
        Ok((crate::Global::Data(d), ..)) if cx.g().data(d).record()
    ) {
        return Err(e.with_note(format!(
            "`{0}` is a record type: a literal is written without its name, \
             `({{ … }}: {0})` where the type isn't known",
            written.text
        )));
    }
    Ok(())
}

/// Whether record type `r` has a field `name`.
fn record_has(g: &Ev, r: DataId, name: &str) -> bool {
    g.data(r).ctors()[0]
        .fields
        .iter()
        .any(|(f, _)| **f == *name)
}

/// Refuses a field name that `d` doesn't have, or one given twice.
fn check_field_names<'n>(
    e: &Elaborator,
    d: DataId,
    names: impl Iterator<Item = &'n ast::Name>,
) -> Result<()> {
    let data = e.kernel.data(d);
    let mut seen: Vec<&ast::Name> = Vec::new();
    for name in names {
        if !data.ctors()[0]
            .fields
            .iter()
            .any(|(f, _)| **f == *name.text)
        {
            return Err(unknown_field(e, d, name));
        }
        if let Some(first) = seen.iter().find(|s| s.text == name.text) {
            return Err(error(
                "E-RECORD-FIELD",
                name.span,
                format!("field `{}` is given twice", name.text),
            )
            .with_label(first.span, "first given here"));
        }
        seen.push(name);
    }
    Ok(())
}

fn unknown_field(e: &Elaborator, d: DataId, name: &ast::Name) -> Diagnostic {
    let data = e.kernel.data(d);
    let fields: Vec<String> = data.ctors()[0]
        .fields
        .iter()
        .map(|(f, _)| format!("`{f}`"))
        .collect();
    let listed = if fields.is_empty() {
        "it has no fields".to_string()
    } else {
        format!("its fields are {}", fields.join(", "))
    };
    error(
        "E-UNKNOWN-FIELD",
        name.span,
        format!(
            "`{}` has no field `{}`",
            e.declared_told(stitchwort_core::pretty::Declaration::Data(d)),
            name.text
        ),
    )
    .with_unknown_field()
    .with_note(listed)
}

/// The record type `ty` is, if it is one; otherwise the error for using
/// `what` (a literal, an update, or `.field`) on it.
fn record_type(cx: &Ctx, ty: &Value, what: &str) -> Result<(DataId, Vec<Value>)> {
    let g = cx.g();
    match force(&g, ty.clone())? {
        Value::Data(d, params) if g.data(d).record() => {
            let doing = match what {
                "this update" => "update a",
                _ => "build a",
            };
            match cx.e.unfinished_record(d, cx.span, doing) {
                Some(e) => Err(e),
                None => Ok((d, params.into_vec())),
            }
        }
        Value::Neutral(stitchwort_core::value::Head::Meta(_), _) => Err(type_unknown(cx, what)),
        other => {
            let error = cx.error(
                "E-NOT-A-RECORD",
                format!("{what} needs a record"),
                format!("this has type `{}`, which isn't a record", cx.show(&other)),
            );
            Err(match other {
                // `{ job, pence }` for a shape given a third column.
                Value::Pi(..) if what != "this update" => error.with_note(
                    "a function is expected here: write `x => { … }`, or, if a call around \
                     this one is given one value too many, leave that value out",
                ),
                _ => error,
            })
        }
    }
}

/// Whether field `k` of `ctor` is one a description lists and a field
/// value can name: it holds data, not a proof. The marks' derived
/// descriptions (`derive_mark.rs`) and a field value's place
/// (`field_value.rs`) count fields by this one test, so a place always
/// means the same field to both.
pub(crate) fn described_field(ctor: &stitchwort_core::globals::Ctor, k: usize) -> bool {
    ctor.field_sorts[k] != Sort::Prop
}

/// The error for using `what` (a literal, an update, or `.field`) on a value
/// whose type is still an unknown.
fn type_unknown(cx: &Ctx, what: &str) -> Diagnostic {
    cx.error(
        "E-CANNOT-INFER",
        format!("can't tell which record type {what} is"),
        "its type isn't known here",
    )
    .with_kind(Kind::CannotInfer)
    .with_note("add a type annotation, as in `(p: Person)`")
}

/// Whether `ty` is a data type that isn't a record, whose values an update
/// rebuilds by their constructor (docs/proposals/variant-fields.md §6).
fn variant(cx: &Ctx, ty: &Value) -> Result<bool> {
    let g = cx.g();
    Ok(matches!(force(&g, ty.clone())?, Value::Data(d, _) if !g.data(d).record()))
}

/// The record types a literal with these fields may be, when nothing says
/// which: those visible by their short name whose fields are exactly the
/// literal's (interfaces left out). Their keys, in declaration order.
fn with_field_names(cx: &Ctx, fields: &[(ast::Name, Expr)]) -> Vec<(DataId, String)> {
    let g = cx.g();
    let written: std::collections::BTreeSet<&str> = fields.iter().map(|(n, _)| &*n.text).collect();
    if written.len() != fields.len() {
        return Vec::new();
    }
    // To the read recorder one question, which reads nothing else: the
    // data types and keys it reads one by one are the session's, more than
    // the module sees.
    crate::reads::note(
        || crate::reads::Ask::FieldNames(field_names_key(&written)),
        || [0; 32],
    );
    crate::reads::unrecorded_unless(false, g.env, || {
        with_field_names_before(cx.e, &written, g.env.data_count())
    })
}

/// [`crate::reads::Ask::FieldNames`]' key: the field names, sorted.
fn field_names_key(written: &std::collections::BTreeSet<&str>) -> String {
    written.iter().copied().collect::<Vec<_>>().join(" ")
}

/// [`with_field_names`] among the data types before `below`, read without
/// recording; `key` is [`field_names_key`]'s. The answer to
/// [`crate::reads::Ask::FieldNames`]: their paths.
pub(crate) fn field_names_answer(e: &crate::Elaborator, key: &str, below: usize) -> [u8; 32] {
    let written: std::collections::BTreeSet<&str> = key.split(' ').collect();
    let g = &e.ev();
    let found = crate::reads::unrecorded_unless(false, g.env, || {
        with_field_names_before(e, &written, below)
    });
    let paths: Vec<String> = (found.iter())
        .map(|(d, _)| g.data(*d).path().to_string())
        .collect();
    crate::reads::answer_strs(paths.iter().map(String::as_str))
}

fn with_field_names_before(
    e: &crate::Elaborator,
    written: &std::collections::BTreeSet<&str>,
    below: usize,
) -> Vec<(DataId, String)> {
    visible_records(e, written, below, false)
}

/// The record types visible by their short name whose fields are the
/// `written` ones and, if `leaving_proofs`, also proof fields (which a
/// typed literal may leave out) and nothing else.
fn visible_records(
    e: &crate::Elaborator,
    written: &std::collections::BTreeSet<&str>,
    below: usize,
    leaving_proofs: bool,
) -> Vec<(DataId, String)> {
    let g = &e.ev();
    (g.env.data_ids())
        .take(below)
        .filter(|&d| {
            let data = g.data(d);
            // A record still being declared has no constructor yet.
            let Some(ctor) = data.ctors().first() else {
                return false;
            };
            let fields_fit = if leaving_proofs {
                ctor.fields.len() > written.len()
                    && written
                        .iter()
                        .all(|w| ctor.fields.iter().any(|(f, _)| &**f == *w))
                    && ctor
                        .fields
                        .iter()
                        .enumerate()
                        .all(|(i, (f, _))| written.contains(&**f) || is_proof_field(g, d, 0, i))
            } else {
                ctor.fields.len() == written.len()
                    && ctor.fields.iter().all(|(f, _)| written.contains(&**f))
            };
            data.record()
                && data.indices().is_empty()
                && !e.tables.interfaces.contains_key(&d)
                && fields_fit
        })
        .filter_map(|d| {
            let key = e.data_key(d);
            let visible = matches!(
                e.resolve(crate::scope::short(&key)),
                crate::scope::Resolved::Found { global: crate::Global::Data(found), rest, .. }
                    if found == d && rest.is_empty()
            );
            visible.then(|| (d, crate::scope::display(&key).to_string()))
        })
        .collect()
}

/// The record types a literal of these fields could be if it left out only
/// proof fields, which a literal with a known type may do: for a note on
/// the error at an untyped one. Not read through the recorder: it only
/// words the error.
fn with_field_names_and_proofs(cx: &Ctx, fields: &[(ast::Name, Expr)]) -> Vec<String> {
    let written: std::collections::BTreeSet<&str> = fields.iter().map(|(n, _)| &*n.text).collect();
    if written.len() != fields.len() {
        return Vec::new();
    }
    crate::reads::unrecorded_unless(false, cx.g().env, || {
        visible_records(cx.e, &written, cx.g().env.data_count(), true)
    })
    .into_iter()
    .map(|(_, key)| key)
    .collect()
}

/// A record literal with no type known: queued (K1, postponement.md §5.4)
/// at a fresh unknown type, which the rest of the declaration may fix;
/// where nothing does, the field-name rule ([`Literal::apply_default`])
/// picks the one record type in scope with exactly its fields, with its
/// parameters to be inferred.
pub(crate) fn infer_literal(cx: &mut Ctx, fields: &[(ast::Name, Expr)]) -> Result<(Term, Value)> {
    let candidates = with_field_names(cx, fields);
    if let Some(d) = open_row_by_names(cx, &candidates) {
        let params = crate::check::fresh_params(cx, d)?;
        let ty = Value::Data(d, params.clone().into());
        let term = open_row_literal(cx, d, &params, fields)?;
        return Ok((crate::check::annotate(cx, term, &ty)?, ty));
    }
    let meta = cx.fresh_meta();
    let ty = cx.eval(&meta)?;
    let term = queue_literal(cx, fields, &ty, &candidates)?;
    Ok((term, ty))
}

/// A record literal read at the type that [`open_row_by_names`] gave.
fn open_row_literal(
    cx: &mut Ctx,
    d: DataId,
    params: &[Value],
    fields: &[(ast::Name, Expr)],
) -> Result<Term> {
    let steps = crate::known_arms::steps(cx.e);
    let at = cx.span;
    let term = literal(cx, d, params, fields);
    let took = crate::known_arms::steps(cx.e) - steps;
    cx.e.decl.further.tried(at, term.is_ok(), took);
    term
}

/// The one of `candidates`, the record types with a literal's fields, if it has a row
/// among its parameters and the literal is to be read at it at once, as if
/// `T _` were written: `let h := { get = small }` for `Host (r: Effects)`, or
/// the same as an item of a list.
///
/// One that waits has its row settled by how it is used, and `use h`, run while
/// nothing says what `h` performs, is taken to perform nothing (SW-8227). A
/// later use may say another type, so only where the definition doesn't check
/// otherwise ([`crate::further`]).
fn open_row_by_names(cx: &Ctx, candidates: &[(DataId, String)]) -> Option<DataId> {
    let [(d, _)] = *candidates else {
        return None;
    };
    let g = cx.g();
    let row = (g.data(d).params().iter()).any(|(_, ty)| {
        matches!(ty.strip_loc(), Term::Data(row, _) if g.env.registry().is_data(Builtin::Row, *row))
    });
    let steps = crate::known_arms::steps(cx.e);
    let further = &cx.e.decl.further;
    (row && further.allowed_alone(cx.span, steps, u64::MAX).is_some()).then_some(d)
}

/// K1: a record literal whose type `expected` has an unknown at its head.
/// It waits before checking any field, so it keeps nothing elaborated
/// (invariant 6 holds trivially). Resumed, it is [`check_record`] at the
/// type now known; its default is SW-805's field-name rule, applied at the
/// end of the declaration only if nothing else has said the type (D2013).
/// The rule still looks only at the literal's field names and the names in
/// scope at the literal (D1991, assumption R1): only when it runs changes.
struct Literal {
    fields: Vec<(ast::Name, Expr)>,
    expected: Value,
    /// The literal, for the error at an implicit argument left unsolved
    /// after its type was chosen at the end ([`crate::Elaborator`]'s
    /// `defaulted_records`).
    span: Span,
    /// The error if nothing says its type.
    error: Diagnostic,
    /// Whether no record type in scope has its fields, so that the error is
    /// to look for one elsewhere.
    unknown: bool,
}

impl crate::queue::Check for Literal {
    fn display(&self, cx: &Ctx) -> Option<String> {
        Some(crate::queue::syntax(&Expr::Record {
            base: None,
            fields: self.fields.clone(),
            span: cx.span,
        }))
    }

    fn resume(&self, cx: &mut Ctx) -> Result<crate::queue::Resumed> {
        let term = check_record(cx, None, &self.fields, &self.expected)?;
        Ok(crate::queue::Resumed::Done(term))
    }

    fn default_priority(&self) -> Option<crate::queue::Priority> {
        Some(crate::queue::Priority::FieldNames)
    }

    fn stuck_error(&self, e: &crate::Elaborator, _blocker: Option<usize>) -> Option<Diagnostic> {
        let mut error = self.error.clone();
        if self.unknown {
            let names: Vec<&str> = self.fields.iter().map(|(n, _)| &*n.text).collect();
            match e.record_elsewhere(&names) {
                Some((note, import)) => {
                    error = error.with_note(note);
                    if let Some((namespace, item)) = import {
                        error = error.with_import(namespace, item);
                    }
                }
                None => error = error.with_note(ANNOTATE),
            }
        }
        Some(error)
    }

    fn waits_for_its_type(&self) -> bool {
        true
    }

    fn fits(&self, cx: &Ctx, ty: &Value) -> Result<bool> {
        let ty = match force(&cx.g(), ty.clone())? {
            eq @ Value::Eq(..) => match crate::reading::for_record(cx, &eq, self.span) {
                Ok(Some(found)) => force(&cx.g(), found.prop)?,
                Ok(None) => return Ok(false),
                Err(e) if crate::undo::fatal(&e) => return Err(e),
                Err(_) => return Ok(false),
            },
            ty => ty,
        };
        Ok(match ty {
            Value::Data(d, _) => {
                let g = cx.g();
                g.data(d).record() && (self.fields.iter()).all(|(n, _)| record_has(&g, d, &n.text))
            }
            Value::Pi(..) | Value::Sort(_) => false,
            _ => true,
        })
    }

    fn apply_default(&self, cx: &mut Ctx) -> Result<bool> {
        debug_assert!(
            cx.e.attempt.queue.settling(),
            "the field-name rule chose a type before the end (invariant 8)"
        );
        let [(d, _)] = with_field_names(cx, &self.fields)[..] else {
            return Ok(false);
        };
        let params = crate::check::fresh_params(cx, d)?;
        let chosen = cx.unify(&Value::Data(d, params.into()), &self.expected)?;
        if chosen {
            let name = cx.g().data(d).name().to_string();
            cx.e.attempt
                .defaulted_records
                .borrow_mut()
                .push((self.span, name));
        }
        Ok(chosen)
    }
}

const ANNOTATE: &str = "add a type annotation, as in `({ x = 0, y = 0 }: Point)`";

/// Queues a record literal at `expected`, whose head is an unknown: the
/// placeholder standing for it. If it is still waiting at the end, with no
/// record type its field names pick, it is reported with the error the
/// field-name rule gives.
fn queue_literal(
    cx: &mut Ctx,
    fields: &[(ast::Name, Expr)],
    expected: &Value,
    candidates: &[(DataId, String)],
) -> Result<Term> {
    let mut unknown = false;
    let mut error = cx
        .error(
            "E-CANNOT-INFER",
            "can't tell which record type this literal is",
            "nothing here says what type it should have",
        )
        .with_kind(Kind::CannotInfer);
    if candidates.len() == 1 {
        error = error.with_note(ANNOTATE);
    }
    if candidates.is_empty() {
        let leaving = with_field_names_and_proofs(cx, fields);
        unknown = leaving.is_empty();
        if !unknown {
            error = error.with_note(ANNOTATE);
        }
        error = error.with_note("no record type in scope has exactly these fields");
        if let [name] = &leaving[..] {
            let shape: Vec<String> = fields
                .iter()
                .map(|(n, _)| format!("{} = …", n.text))
                .collect();
            let shape = shape.join(", ");
            error = error.with_note(format!(
                "`{name}` has these fields and proof fields, which a literal of known type may \
                 leave out; annotate the literal, as in `({{ {shape} }}: {name})`"
            ));
        } else if leaving.len() > 1 {
            let names: Vec<String> = leaving.iter().map(|k| format!("`{k}`")).collect();
            error = error.with_note(format!(
                "these record types have these fields and proof fields, which a literal of \
                 known type may leave out: {}; annotate the literal with one",
                names.join(", ")
            ));
        }
    } else if candidates.len() > 1 {
        let names: Vec<String> = candidates.iter().map(|(_, k)| format!("`{k}`")).collect();
        error = error.with_note(format!(
            "more than one record type has exactly these fields: {}",
            names.join(", ")
        ));
        let shape: Vec<String> = fields
            .iter()
            .map(|(n, _)| format!("{} = …", n.text))
            .collect();
        error = error.with_note(format!(
            "pick one with a type annotation, as in `({{ {} }}: {})`",
            shape.join(", "),
            candidates[0].1
        ));
    }
    let literal = Literal {
        fields: fields.to_vec(),
        expected: expected.clone(),
        span: cx.span,
        error,
        unknown,
    };
    crate::queue::queue_without_error(cx, Rc::new(literal), expected.clone(), expected.clone())
}

/// Where a literal's or update's fields are written, for an error about
/// them all: from the first field's name to the last's value.
pub(crate) fn fields_span(cx: &Ctx, fields: &[(ast::Name, Expr)]) -> Span {
    match (fields.first(), fields.last()) {
        (Some((first, _)), Some((_, last))) => first.span.to(last.span()),
        _ => cx.span,
    }
}

/// A record literal or update, checked against `expected`.
pub(crate) fn check_record(
    cx: &mut Ctx,
    base: Option<&Expr>,
    fields: &[(ast::Name, Expr)],
    expected: &Value,
) -> Result<Term> {
    match base {
        None => {
            if let Value::Neutral(stitchwort_core::value::Head::Meta(_), _) =
                force(&cx.g(), expected.clone())?
            {
                let candidates = with_field_names(cx, fields);
                if let Some(d) = open_row_by_names(cx, &candidates) {
                    let params = crate::check::fresh_params(cx, d)?;
                    let ty = Value::Data(d, params.clone().into());
                    if crate::undo::unify(cx, expected, &ty)? {
                        return open_row_literal(cx, d, &params, fields);
                    }
                }
                return queue_literal(cx, fields, expected, &candidates);
            }
            let (d, params) = record_type(cx, expected, "this record literal")?;
            literal(cx, d, &params, fields)
        }
        Some(base) => {
            if variant(cx, expected)? {
                let base = check(cx, base, expected)?;
                return crate::shared::variant_update(cx, base, expected, fields);
            }
            if let Some(term) = changing_update(cx, base, fields, expected)? {
                return Ok(term);
            }
            let written = base;
            let base = check(cx, base, expected)?;
            // The base may have told what `expected` is.
            if variant(cx, expected)? {
                return crate::shared::variant_update(cx, base, expected, fields);
            }
            if type_waits(cx, expected)? {
                return queue_update(cx, written, base, fields, expected);
            }
            update(cx, base, expected, None, fields)
        }
    }
}

/// Whether `ty` is still an unknown that the rest of the declaration may
/// solve, so that an update of a value of that type can wait for it.
fn type_waits(cx: &Ctx, ty: &Value) -> Result<bool> {
    Ok(matches!(
        force(&cx.g(), ty.clone())?,
        Value::Neutral(stitchwort_core::value::Head::Meta(_), _)
    ))
}

/// A record update whose base has a type not known yet: `{ book | … }`
/// where `book` is what `State.get ()` gave inside a lambda, whose row is
/// compared with the function's only after the call the lambda is passed to.
/// It waits with its base elaborated and its fields as written, and is the
/// update at the base's type once that is known; the type it makes is the
/// base's, so a waiting update never changes a parameter.
struct Update {
    written: Expr,
    base: Term,
    fields: Vec<(ast::Name, Expr)>,
    ty: Value,
}

impl crate::queue::Check for Update {
    fn display(&self, cx: &Ctx) -> Option<String> {
        Some(crate::queue::syntax(&Expr::Record {
            base: Some(Box::new(self.written.clone())),
            fields: self.fields.clone(),
            span: cx.span,
        }))
    }

    fn resume(&self, cx: &mut Ctx) -> Result<crate::queue::Resumed> {
        let term = if variant(cx, &self.ty)? {
            crate::shared::variant_update(cx, self.base.clone(), &self.ty, &self.fields)?
        } else {
            update(cx, self.base.clone(), &self.ty, None, &self.fields)?
        };
        Ok(crate::queue::Resumed::Done(term))
    }

    fn may_want_facts(&self) -> bool {
        true
    }
}

/// Queues the update of `base`, whose type `ty` has an unknown at its head:
/// the placeholder standing for it. Still waiting at the end, it is the
/// error it would have been in place.
fn queue_update(
    cx: &mut Ctx,
    written: &Expr,
    base: Term,
    fields: &[(ast::Name, Expr)],
    ty: &Value,
) -> Result<Term> {
    let update = Update {
        written: written.clone(),
        base,
        fields: fields.to_vec(),
        ty: ty.clone(),
    };
    let error = type_unknown(cx, "this update");
    crate::queue::queue(cx, Rc::new(update), ty.clone(), ty.clone(), error)
}

/// A record update, inferring its type from its base.
pub(crate) fn infer_update(
    cx: &mut Ctx,
    base: &Expr,
    fields: &[(ast::Name, Expr)],
) -> Result<(Term, Value)> {
    let written = base;
    let (base, ty) = infer(cx, base)?;
    let (base, ty) = insert(cx, base, ty)?;
    if variant(cx, &ty)? {
        return Ok((crate::shared::variant_update(cx, base, &ty, fields)?, ty));
    }
    if type_waits(cx, &ty)? {
        return Ok((queue_update(cx, written, base, fields, &ty)?, ty));
    }
    let Ok((d, params)) = record_type(cx, &ty, "this update") else {
        return Ok((update(cx, base, &ty, None, fields)?, ty));
    };
    check_field_names(cx.e, d, fields.iter().map(|(n, _)| n))?;
    let uses = param_uses(&cx.g(), d, fields);
    if !uses.iter().any(|u| matches!(u, ParamUse::Free)) {
        return Ok((update(cx, base, &ty, None, fields)?, ty));
    }
    // The update as written first, so a literal in it is checked against the
    // parameters the base has (`{ w | at = 5 }` stays a `W Int`); only if that
    // fails may the parameters its new fields mention change.
    let kept = crate::undo::attempt(cx, |cx| update(cx, base.clone(), &ty, None, fields))?;
    if let Some(term) = kept {
        return Ok((term, ty));
    }
    let mut result = params;
    for (i, u) in uses.iter().enumerate() {
        if matches!(u, ParamUse::Free) {
            let ty = eval(&cx.g(), &result[..i], &cx.g().data(d).params()[i].1)?;
            let meta = cx.fresh_meta_of(&ty);
            result[i] = cx.eval(&meta)?;
        }
    }
    let term = update(cx, base, &ty, Some(result.clone()), fields)?;
    Ok((term, Value::Data(d, result.into())))
}

/// What an update does with one of the record's type parameters.
enum ParamUse {
    /// Only replaced fields mention it: the update may change it.
    Free,
    /// A kept field has a type that mentions it (named), so it stays.
    KeptField(String),
    /// Another parameter's type mentions it (named), so it stays.
    Parameter(String),
    /// No replaced field mentions it, or no field does at all.
    Unused,
}

/// For each parameter of record `d`, what an update of `fields` does with it
/// (as in Haskell's type-changing update: a parameter can change only if
/// every field whose type mentions it is replaced).
fn param_uses(g: &Ev, d: DataId, fields: &[(ast::Name, Expr)]) -> Vec<ParamUse> {
    let data = g.data(d);
    let np = data.params().len();
    let ctor = &data.ctors()[0];
    let replaced = |f: &str| fields.iter().any(|(n, _)| n.text == f);
    (0..np)
        .map(|k| {
            // Parameter `k` as a variable in field `j`'s type, which is in
            // the context of the parameters and then the earlier fields.
            let in_field = |j: usize| ctor.fields[j].1.mentions(j + np - 1 - k);
            let kept =
                (0..ctor.fields.len()).find(|&j| !replaced(&ctor.fields[j].0) && in_field(j));
            if let Some(j) = kept {
                return ParamUse::KeptField(ctor.fields[j].0.to_string());
            }
            if let Some(p) = (k + 1..np).find(|&p| data.params()[p].1.mentions(p - 1 - k)) {
                return ParamUse::Parameter(data.params()[p].0.to_string());
            }
            if (0..ctor.fields.len()).any(|j| replaced(&ctor.fields[j].0) && in_field(j)) {
                ParamUse::Free
            } else {
                ParamUse::Unused
            }
        })
        .collect()
}

/// `{ base | f = e, … }` checked against `expected` when the base's type
/// differs from it in parameters (`{ t | start = f t.start }`: a `Timed Int`
/// made a `Timed Nat`); `None` if the base's type is `expected`, or can't be
/// told without it, which the caller elaborates as it always has. A
/// parameter that would have to change but can't is an error naming the kept
/// field that fixes it.
fn changing_update(
    cx: &mut Ctx,
    base: &Expr,
    fields: &[(ast::Name, Expr)],
    expected: &Value,
) -> Result<Option<Term>> {
    let g = cx.g();
    let Value::Data(d, wanted) = force(&g, expected.clone())? else {
        return Ok(None);
    };
    cx.e.check_abstract(d, fields_span(cx, fields), Use::Update)?;
    let data = g.data(d);
    if !data.record()
        || data.ctors().is_empty()
        || data.params().is_empty()
        || fields
            .iter()
            .any(|(n, _)| !data.ctors()[0].fields.iter().any(|(f, _)| **f == *n.text))
    {
        return Ok(None);
    }
    let uses = param_uses(&g, d, fields);
    if uses.iter().all(|u| matches!(u, ParamUse::Unused)) {
        return Ok(None);
    }
    // The base's type, learnt without committing to anything.
    let snapshot = crate::undo::Snapshot::take(cx);
    let found = infer(cx, base).and_then(|(term, ty)| insert(cx, term, ty));
    let learnt = match found {
        Ok((_, ty)) => match force(&cx.g(), ty.clone())? {
            Value::Data(d2, have) if d2 == d => Some((ty, have)),
            _ => None,
        },
        Err(e) if crate::undo::fatal(&e) => return Err(e),
        Err(_) => None,
    };
    let same = match &learnt {
        Some((ty, _)) => match cx.unify(ty, expected) {
            Ok(same) => same,
            // Out of steps, stack or time, nothing after this can finish.
            Err(e) if cx.g().machine.budget.exhausted().is_some() => return Err(e),
            // A type too large to write into an unknown ends only this
            // comparison: parameter by parameter the update may still check.
            Err(_) => false,
        },
        None => true,
    };
    snapshot.restore(cx);
    let Some((_, have)) = learnt.filter(|_| !same) else {
        return Ok(None);
    };
    for k in 0..data.params().len() {
        if matches!(uses[k], ParamUse::Free) || crate::undo::unify(cx, &have[k], &wanted[k])? {
            continue;
        }
        let name = &data.params()[k].0;
        let (old, new) = (cx.show(&have[k]), cx.show(&wanted[k]));
        let why = match &uses[k] {
            ParamUse::KeptField(kept) => format!(
                "the kept field `{kept}` has a type that mentions `{name}`, so `{name}` stays `{old}`"
            ),
            ParamUse::Parameter(other) => format!(
                "the type of the parameter `{other}` depends on `{name}`, so `{name}` stays `{old}`"
            ),
            _ => format!("no replaced field mentions `{name}`, so it stays `{old}`"),
        };
        let mut error = cx.error(
            "E-RECORD-UPDATE",
            format!("this update can't change `{name}` from `{old}` to `{new}`"),
            why,
        );
        if let ParamUse::KeptField(kept) = &uses[k] {
            error = error.with_note(format!(
                "a type parameter can change only if every field whose type mentions it is \
                 replaced: give a new `{kept}` too"
            ));
        }
        return Err(error);
    }
    let (base, ty) = infer(cx, base)?;
    let (base, ty) = insert(cx, base, ty)?;
    Ok(Some(update(
        cx,
        base,
        &ty,
        Some(wanted.into_vec()),
        fields,
    )?))
}

/// `{ f = e, … }` at record `d` with parameters `params`: every field given
/// once, in any order. Fields are checked in declaration order, since a
/// field's type can mention earlier fields; that doesn't change the order
/// they run in (docs/proposals/records.md §6.1).
fn literal(
    cx: &mut Ctx,
    d: DataId,
    params: &[Value],
    fields: &[(ast::Name, Expr)],
) -> Result<Term> {
    let g = cx.g();
    cx.e.check_abstract(d, fields_span(cx, fields), Use::Build)?;
    check_field_names(cx.e, d, fields.iter().map(|(n, _)| n))?;
    fields.iter().for_each(|(n, _)| cx.e.note_field(d, n));
    let ctor = &g.data(d).ctors()[0];
    // An interface's superclass fields may be left out: they're filled in
    // (docs/proposals/interfaces.md §5.8 (a)).
    let supers: Vec<usize> = match cx.e.tables.interfaces.get(&d) {
        Some(info) => info.supers.iter().map(|(i, _)| *i).collect(),
        None => Vec::new(),
    };
    let missing: Vec<(usize, String)> = ctor
        .fields
        .iter()
        .enumerate()
        .filter(|(i, (f, _))| {
            !supers.contains(i)
                && cx.e.field_default(d, 0, *i).is_none()
                && !fields.iter().any(|(n, _)| *n.text == **f)
        })
        .map(|(i, (f, _))| (i, format!("`{f}`")))
        .collect();
    // Proof fields left out are looked for below; any other field left out
    // is today's error, naming every field missing.
    if missing.iter().any(|(i, _)| !is_proof_field(&g, d, 0, *i)) {
        let missing: Vec<String> = missing.into_iter().map(|(_, f)| f).collect();
        let defaulted = cx.e.defaulted_fields(d, 0);
        let mut error = cx.error(
            "E-RECORD-FIELD",
            format!(
                "this `{}` is missing {}",
                cx.e.declared_told(stitchwort_core::pretty::Declaration::Data(d)),
                missing.join(", ")
            ),
            if defaulted.is_empty() {
                "every field must be given"
            } else {
                "every field without a default value must be given"
            },
        );
        if let Some(note) = crate::defaults::defaulted_note(&defaulted) {
            error = error.with_note(note);
        }
        return Err(error);
    }
    if cx.e.tables.field_defaults.contains_key(&d) {
        // Fields left out are their defaults (docs/proposals/named-arguments.md
        // §5.1); a record with defaults isn't an interface, so none is a
        // superclass, and the others left out are proofs.
        let mut proof = |cx: &mut Ctx, i: usize, ty: &Value| -> Result<Term> {
            debug_assert!(is_proof_field(&g, d, 0, i), "only a proof is looked for");
            find_left_out_proof(cx, (d, 0), &ctor.fields[i].0, ty)
        };
        return Ok(crate::defaults::construct(cx, d, 0, params, fields, &mut proof)?.0);
    }
    let terms = crate::row_joins::check_fields(cx, (d, 0), params, |cx, at| {
        let mut env = params.to_vec();
        let mut terms = Vec::new();
        for (i, (field, field_ty)) in ctor.fields.iter().enumerate() {
            at.field(cx, i);
            let ty = eval(&g, &env, field_ty)?;
            let term = match fields.iter().find(|(n, _)| *n.text == **field) {
                Some((_, expr)) => {
                    cx.by_computing_field =
                        crate::check::bare_by_computing(expr).then(|| field.to_string());
                    let checked = check(cx, expr, &ty);
                    cx.by_computing_field = None;
                    checked?
                }
                None if !supers.contains(&i) => find_left_out_proof(cx, (d, 0), field, &ty)?,
                None => {
                    // An omitted superclass: a typed unknown, with an obligation
                    // to find it, before the later fields are checked; solved now
                    // if it can be, otherwise with the declaration's others.
                    let meta = crate::check::implicit_arg(cx, Icit::Auto, &ty);
                    cx.e.solve_now(&meta)?;
                    meta
                }
            };
            env.push(if kernel::later_types_mention(&ctor.fields, i) {
                cx.eval(&term)?
            } else {
                unused()
            });
            terms.push(term);
        }
        Ok(terms)
    })?;
    Ok(Term::ctor(d, 0, terms))
}

/// Whether field `i` of constructor `c` of `d` is a proof: its declared
/// type's sort is `Prop`. Decided from the declaration, never from a
/// literal's values: a field `x: a` is a proof only when the declaration
/// gives `a` the sort `Prop` (a parameter `(a: Prop)`), not because a
/// literal happens to instantiate it with a proposition.
pub(crate) fn is_proof_field(g: &Ev, d: DataId, c: usize, i: usize) -> bool {
    g.data(d).ctors()[c].field_sorts.get(i) == Some(&Sort::Prop)
}

/// A proof field `field` of constructor `c` of `d` left out of a literal, `{ … }` or
/// `C { … }`: found now as an `[auto]` argument's proof is (a fact in
/// scope, a decision procedure, a short step from the facts;
/// docs/proposals/effectful-let-facts.md §4(c1)). Not found is
/// `E-RECORD-FIELD` with the reason; decided false is `E-AUTO-FALSE` naming
/// the field. A goal that still has an unknown in it is left as an
/// ordinary `[auto]` obligation, solved with the declaration's others, as
/// unification may yet settle it.
pub(crate) fn find_left_out_proof(
    cx: &mut Ctx,
    (d, c): (DataId, usize),
    field: &str,
    ty: &Value,
) -> Result<Term> {
    if crate::interfaces::has_unsolved(cx, ty)? {
        return Ok(crate::check::proof_field_arg(cx, field, ty));
    }
    let call = cx.auto_call.take();
    let mut failure = None;
    let found = crate::undo::transaction(cx, |cx| {
        match crate::queue::counted_search(cx, ty, crate::queue::Search::Auto, |cx| {
            auto::prove(cx, ty, 0)
        }) {
            Ok(proof) => Ok(Some(proof)),
            Err(e) if crate::undo::fatal(&e) => Err(e),
            Err(e) => {
                failure = Some(e);
                Ok(None)
            }
        }
    });
    cx.auto_call = call;
    if found.as_ref().is_ok_and(Option::is_none) {
        // The enclosing `match` may check this arm again with its equation.
        cx.note_equation_wanted(&[ty]);
    }
    if let Some(proof) = found? {
        return Ok(proof);
    }
    let failure = failure.expect("a failed search gives its error");
    if failure.code == "E-AUTO-FALSE" {
        let mut failure = failure;
        failure.message = format!("{}, so `{field}` can't be filled", failure.message);
        return Err(failure);
    }
    // A table's columns that don't make its row again: what differs is the
    // error, not that the field was left out.
    if failure.kind == Kind::NoInstance {
        let goal = force(&cx.g(), ty.clone())?;
        let call = cx.auto_call.replace(auto::Wanted::Field(field.into()));
        let differs = auto::record_made_again(cx, &goal, &failure);
        cx.auto_call = call;
        if let Some(differs) = differs? {
            return Err(differs.with_kind(Kind::Other));
        }
    }
    let shown = cx.show(ty);
    let record = match cx.g().data(d).record() {
        true => (cx.e).declared_told(stitchwort_core::pretty::Declaration::Data(d)),
        false => cx.e.ctor_told(d, c),
    };
    let mut error = cx
        .error(
            "E-RECORD-FIELD",
            format!("this `{record}` is missing `{field}`"),
            format!(
                "a proof field left out is looked for among the facts here, and `{shown}` \
                 isn't one of them"
            ),
        )
        .with_note(format!(
            "give it (`{field} = …`), or establish it above this line"
        ));
    if failure.code != "E-AUTO-STUCK" {
        error = error.with_note(format!("looking for it: {}", failure.message));
    }
    Err(error)
}

/// `{ base | f = e, … }`, where `base : ty`: a new record with the given
/// fields replaced and the others projected from `base`, which is evaluated
/// once. A later field whose type mentions a replaced one must be replaced
/// too (DESIGN.md §9), but for a proof field, which is looked for as one left
/// out of a literal is. The new record has `ty`'s parameters, or `result`
/// (those only replaced fields mention may differ from the base's).
fn update(
    cx: &mut Ctx,
    base: Term,
    ty: &Value,
    result: Option<Vec<Value>>,
    fields: &[(ast::Name, Expr)],
) -> Result<Term> {
    let g = cx.g();
    let (d, params) = record_type(cx, ty, "this update")?;
    cx.e.check_abstract(d, fields_span(cx, fields), Use::Update)?;
    let uses = param_uses(&g, d, fields);
    let new_ty = match &result {
        Some(new) => Value::Data(d, new.clone().into()),
        None => ty.clone(),
    };
    let new_params = result.unwrap_or_else(|| params.clone());
    check_field_names(cx.e, d, fields.iter().map(|(n, _)| n))?;
    fields.iter().for_each(|(n, _)| cx.e.note_field(d, n));
    let data = g.data(d);
    let ctor = &data.ctors()[0];
    // The fields the new record doesn't have from `base`.
    let mut new: Vec<bool> = (ctor.fields.iter())
        .map(|(f, _)| fields.iter().any(|(n, _)| *n.text == **f))
        .collect();
    // For each proof field to be looked for, the new one its type mentions.
    let mut looked: Vec<Option<String>> = vec![None; new.len()];
    for (j, (field, field_ty)) in ctor.fields.iter().enumerate() {
        if new[j] {
            continue;
        }
        let Some(i) = (0..j).find(|i| new[*i] && field_ty.mentions(j - 1 - i)) else {
            continue;
        };
        let dep = &ctor.fields[i].0;
        if !is_proof_field(&g, d, 0, j) {
            return Err(needs_updating(cx, dep, field));
        }
        new[j] = true;
        looked[j] = Some(dep.to_string());
    }
    // A base that isn't a variable is bound to one first, so it's evaluated
    // once, rather than once per field taken from it. The binding is a
    // transparent `let` (SW-386, D1091): the variable stands for the base
    // itself, so a new value whose type mentions the base's fields
    // (`ys: Vec Nat (pick b r).n` for `xs: Vec Nat n`) fits the type the
    // kept fields give it (`Vec Nat %record.n`).
    let mark = cx.mark();
    // The `let`'s type, if the base is bound.
    let bound = match base.strip_loc() {
        Term::Var(_) => None,
        _ => {
            let ty_term = cx.quote_folded(ty)?;
            cx.define(
                None,
                "%record".into(),
                ty.clone(),
                ty_term.clone(),
                base.clone(),
            )?;
            Some(ty_term)
        }
    };
    let base_term = match bound {
        Some(_) => Term::Var(0),
        None => base.clone(),
    };
    let result = update_fields(
        cx,
        d,
        &params,
        &new_params,
        &uses,
        &base_term,
        fields,
        &looked,
    );
    cx.reset(mark);
    let body = result?;
    match bound {
        // Annotated, as the constructor alone may not be inferable.
        Some(ty_term) => Ok(Term::Ann(
            Rc::new(Term::let_("%record".into(), ty_term, base, body)),
            Rc::new(cx.quote_folded(&new_ty)?),
        )),
        None => Ok(body),
    }
}

/// The error for a record update that replaces the field `dep` and not `field`,
/// whose type mentions it.
fn needs_updating(cx: &Ctx, dep: &str, field: &str) -> Diagnostic {
    cx.error(
        "E-RECORD-UPDATE",
        format!("updating `{dep}` needs `{field}` updated too"),
        format!("the type of `{field}` mentions `{dep}`"),
    )
    .with_note(format!(
        "give a new `{field}` for the new `{dep}`: `{{ … | {dep} = …, {field} = … }}`"
    ))
}

/// The proof of the field `field` of a record update, of type `ty`, which
/// mentions the replaced `dep`: found as one left out of a literal is.
fn updated_proof(cx: &mut Ctx, d: DataId, dep: &str, field: &str, ty: &Value) -> Result<Term> {
    find_left_out_proof(cx, (d, 0), field, ty).map_err(|e| {
        if crate::undo::fatal(&e) || !crate::check::wants_test_fact(&e) {
            return e;
        }
        let shown = cx.show(ty);
        needs_updating(cx, dep, field)
            .with_note(format!(
                "a proof field is looked for among the facts here, and `{shown}` isn't one of them"
            ))
            .with_kind(Kind::StuckGoal)
    })
}

/// A replaced field of a record update, as an error frame (D2091): if the
/// field's value didn't fit and its type mentions a parameter a kept field
/// pins (`pinned`, the parameter and that field), it says so, also for a
/// check inside the value that waits and fails later.
struct PinnedFrame {
    pinned: Option<(String, String)>,
}

impl crate::queue::ErrorFrame for PinnedFrame {
    fn map(&self, _cx: &mut Ctx, e: Diagnostic) -> Diagnostic {
        match &self.pinned {
            Some((param, kept)) if e.code == "E-TYPE-MISMATCH" => e.with_note(format!(
                "`{param}` can't change here: the kept field `{kept}` has a type that mentions \
                 it; replace `{kept}` too, or keep `{param}`"
            )),
            _ => e,
        }
    }
}

/// The fields of an update, in the context where `base` is a variable. Those
/// `looked` for are proofs that mention the replaced field given there.
#[allow(clippy::too_many_arguments)]
fn update_fields(
    cx: &mut Ctx,
    d: DataId,
    params: &[Value],
    new_params: &[Value],
    uses: &[ParamUse],
    base: &Term,
    fields: &[(ast::Name, Expr)],
    looked: &[Option<String>],
) -> Result<Term> {
    let g = cx.g();
    let data = g.data(d);
    let ctor = &data.ctors()[0];
    let np = params.len();
    // The replaced fields are checked against the new parameters, the others
    // taken from `base` at its own.
    let mut env = new_params.to_vec();
    let mut terms = Vec::new();
    for (i, (field, field_ty)) in ctor.fields.iter().enumerate() {
        let ty = eval(&g, &env, field_ty)?;
        let term = match fields.iter().find(|(n, _)| *n.text == **field) {
            Some((_, expr)) => crate::queue::framed(
                cx,
                |cx| check(cx, expr, &ty),
                |_| {
                    // A type parameter a kept field fixes, which this
                    // field's type mentions: said, if the field's value
                    // didn't fit.
                    let pinned = (0..np).find_map(|k| match &uses[k] {
                        ParamUse::KeptField(kept) if field_ty.mentions(i + np - 1 - k) => {
                            Some((data.params()[k].0.to_string(), kept.to_string()))
                        }
                        _ => None,
                    });
                    PinnedFrame { pinned }
                },
            )?,
            None if let Some(dep) = &looked[i] => updated_proof(cx, d, dep, field, &ty)?,
            None => {
                let Some(proj) = cx.e.tables.records.get(&d).and_then(|r| r.projections[i]) else {
                    return Err(cx.error(
                        "E-PROP-ELIM",
                        format!("can't take field `{field}` out of a proof"),
                        format!("`{}` is a proposition, so give `{field}` here", data.name()),
                    ));
                };
                let mut term = Term::Def(proj);
                for p in params {
                    term = Term::app_icit(term, cx.quote_folded(p)?, Icit::Implicit);
                }
                Term::app(term, base.clone())
            }
        };
        env.push(if kernel::later_types_mention(&ctor.fields, i) {
            cx.eval(&term)?
        } else {
            unused()
        });
        terms.push(term);
    }
    Ok(Term::ctor(d, 0, terms))
}
