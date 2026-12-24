//! The instance a mark asks for (`@[json] type T`, `Std.Json.Codec T`),
//! made at its own turn in the module's order.
//!
//! The parser leaves a placeholder for it beside the type, a signature
//! without equations (`stitchwort_syntax::marks`), which the module orders
//! as the instance it stands for (`module.rs`, `instance_edges`). When its
//! turn comes the type is checked, and so is every instance the module
//! declares that a field could need, wherever it is written. So what the
//! generated code depends on is read from the checked type, not from how
//! the declaration is spelt: which fields are proofs is by their sort, and
//! that a field converts is asked of the instance search itself, before
//! anything is generated, so that the error is about the field.
//!
//! The functions are generated as source and checked as any definition,
//! like the derived `Show` (`derive_show.rs`); navigation is told nothing
//! about them, since none of it is in the file.

use stitchwort_core::value::{eval, force, unused};
use stitchwort_core::{DataId, Name, Sort, Term, Value};
use stitchwort_syntax::ast::Decl;
use stitchwort_syntax::marks::{self, FieldKind, Marked};
use stitchwort_syntax::{Diagnostic, Kind, Span};

use crate::attributes::{FieldProblem, mark_field_error, mark_proof_error};
use crate::check::Ctx;
use crate::module::{Status, unparsed_body};
use crate::{Elaborator, Global, Result, interfaces};

impl Elaborator {
    /// Checks the instance `marked` asks for, in place of `placeholder`,
    /// the module's item `index`. The errors found, each with its item.
    pub(crate) fn marked_instance(
        &mut self,
        index: usize,
        placeholder: &Decl,
        marked: &Marked,
    ) -> Vec<(usize, Diagnostic)> {
        // The type has an error of its own: checking the placeholder's
        // signature, which names it, says so as any use of it would.
        let Some(d) = self.declared_type(&marked.name().text) else {
            let errors = self.group(&[(index, placeholder, &[])], false);
            // The signature repeats the type's parameters, so it can fail
            // with the type's own error: it only waits for the type then.
            let type_failed = (self.unit.module.items[index].deps.iter())
                .any(|dep| self.unit.module.items[dep.item].status == Status::Failed);
            if type_failed && !errors.is_empty() {
                return vec![(index, self.failed_global(marked.name()))];
            }
            return errors;
        };
        let kinds: Vec<Vec<FieldKind>> = (self.kernel.data(d).ctors().iter())
            .map(|ctor| {
                (ctor.fields.iter().zip(&ctor.field_sorts))
                    .map(|((_, ty), sort)| {
                        if *sort == Sort::Prop {
                            FieldKind::Proof
                        } else if crate::derive::mentions_group(ty, &[d]) {
                            FieldKind::HoldsItself
                        } else {
                            FieldKind::Data
                        }
                    })
                    .collect()
            })
            .collect();
        let generated = match marks::generate(marked, &|c, k| kinds[c][k]) {
            Ok(generated) => generated,
            Err(e) => return self.failed_mark(index, placeholder, marked, vec![*e]),
        };
        match self.mark_field_errors(d, marked) {
            Ok(errors) if errors.is_empty() => {}
            Ok(errors) => return self.failed_mark(index, placeholder, marked, errors),
            Err(e) => return self.failed_mark(index, placeholder, marked, vec![e]),
        }
        self.flush_navigation();
        let nav = self.present.nav.take();
        let mut errors = Vec::new();
        let reader = generated.groups.len().saturating_sub(1);
        for (n, group) in generated.groups.iter().enumerate() {
            self.clear_metas();
            if let Err(e) = self.definitions(group) {
                // The reader is where a proof field is decided again.
                let e = if n == reader && e.kind == Kind::NoInstance {
                    mark_proof_error(marked.mark, &marked.name().text, &e)
                } else {
                    e
                };
                errors.push(e);
                break;
            }
        }
        let errors = if errors.is_empty() {
            self.group(&[(index, placeholder, &generated.instance)], false)
        } else {
            self.failed_mark(index, placeholder, marked, errors)
        };
        self.clear_metas();
        self.present.nav = nav;
        errors
    }

    /// The checked type a declaration of this module calls `name`.
    fn declared_type(&self, name: &str) -> Option<DataId> {
        match self.resolve_any(name) {
            crate::scope::Resolved::Found {
                global: Global::Data(d),
                ..
            } => Some(d),
            // A type's name may be a constructor's too (a new type's
            // always is, and another type's may be): the type is meant.
            crate::scope::Resolved::Ambiguous(keys, _) => {
                let key = self.only_type(&keys)?;
                match self.scope.stored(key) {
                    Some((Global::Data(d), _)) => Some(*d),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// The errors of a mark whose instance can't be made. The instance is
    /// still declared, as one whose body has an error, so that what
    /// converts the type waits for it instead of being told the type has
    /// no mark.
    fn failed_mark(
        &mut self,
        index: usize,
        placeholder: &Decl,
        marked: &Marked,
        errors: Vec<Diagnostic>,
    ) -> Vec<(usize, Diagnostic)> {
        let mut bodiless = placeholder.clone();
        if let Decl::Signature { syntax_error, .. } = &mut bodiless {
            *syntax_error = Some(marked.at);
        }
        self.clear_metas();
        // Its one error is that it has no body, for which `errors` stand.
        self.group(&[(index, &bodiless, &[])], false);
        errors.into_iter().map(|e| (index, e)).collect()
    }

    /// An error for each field of the marked type `d` that can't convert:
    /// a data field whose type has no instance of the mark's interface, or
    /// whose type depends on another field.
    fn mark_field_errors(&mut self, d: DataId, marked: &Marked) -> Result<Vec<Diagnostic>> {
        let Decl::Data { ctors: written, .. } = &marked.decl else {
            unreachable!("a mark is on a data type")
        };
        let mark = marked.mark;
        let Some(Global::Data(interface)) = self.scope.get(mark.interface).map(|(g, _)| g) else {
            return Ok(Vec::new());
        };
        self.clear_metas();
        let ty_name = &marked.name().text;
        let mut errors = Vec::new();
        // The fields to ask about, with where they are written.
        let mut asks = Vec::new();
        let params: Vec<(Name, Term)> = self.kernel.data(d).params().to_vec();
        {
            let g = &self.ev();
            let data = g.data(d);
            let union = data.ctors().len() > 1;
            for (c, ctor) in data.ctors().iter().enumerate() {
                for (k, (_, ty)) in ctor.fields.iter().enumerate() {
                    let Some(field) = written.get(c).and_then(|w| w.fields.get(k)) else {
                        continue;
                    };
                    if ctor.field_sorts[k] == Sort::Prop {
                        continue;
                    }
                    let what = if union {
                        format!("`{}` of `{}`", field.name.text, ctor.name)
                    } else {
                        format!("`{}`", field.name.text)
                    };
                    if (0..k).any(|j| ty.mentions(k - 1 - j)) {
                        errors.push(
                            Diagnostic::error(
                                "E-MARK-FIELD",
                                format!(
                                    "`{ty_name}` can't be marked `@[{}]`: the type of its field \
                                     {what} depends on a field before it",
                                    mark.name
                                ),
                            )
                            .with_label(field.ty.span(), "depends on another field")
                            .with_label(marked.at, "marked here")
                            .with_note(
                                "a field's form is fixed by the type, so it can't follow from \
                                 another field's value: give the type its conversion by hand",
                            ),
                        );
                        continue;
                    }
                    // A field that names its codec asks for no instance,
                    // and one that holds the type again calls the functions
                    // being made.
                    if (field.attrs.iter()).any(|a| mark.chooses_codec(&a.name.text))
                        || crate::derive::mentions_group(ty, &[d])
                    {
                        continue;
                    }
                    asks.push((what, field.ty.span(), k, ty.clone()));
                }
            }
        }
        let refused: Vec<(DataId, Span)> = (self.unit.module.refused_marks.iter())
            .filter_map(|name| Some((self.declared_type(&name.text)?, name.span)))
            .collect();
        // Asked as the generated code will: under the type's parameters,
        // each parameter that is a type with its own instance.
        let mut cx = Ctx::new(self, marked.at);
        for (x, ty) in &params {
            let ty = cx.eval(ty)?;
            cx.bind_hidden(x.clone(), ty);
        }
        for (j, (_, ty)) in params.iter().enumerate() {
            if matches!(ty.strip_loc(), Term::Sort(Sort::Type(0))) {
                cx.bind_hidden(
                    format!("%codec{j}").as_str().into(),
                    Value::Data(interface, vec![cx.env[j].clone()].into()),
                );
            }
        }
        for (what, span, k, ty) in asks {
            // No earlier field is mentioned (above), so none has a value.
            let env: Vec<Value> = (cx.env[..params.len()].iter().cloned())
                .chain((0..k).map(|_| unused()))
                .collect();
            let value = {
                let g = cx.g();
                force(&g, eval(&g, &env, &ty)?)?
            };
            let Some(wanted) = without_instance(&mut cx, interface, &value, true)? else {
                continue;
            };
            // Its mark has an error, which the parser reported: this field
            // fails for it without another.
            if let Value::Data(held, _) = &wanted
                && let Some((_, at)) = refused.iter().find(|(d, _)| d == held)
            {
                errors.push(unparsed_body(*at));
                continue;
            }
            let problem = match &wanted {
                Value::Pi(..) => FieldProblem::Function,
                Value::Data(held, args) => {
                    let library = cx.e.data_key(*held).starts_with("Std.");
                    if library {
                        FieldProblem::Library
                    } else if args.iter().next().is_none() {
                        FieldProblem::Unmarked
                    } else {
                        FieldProblem::Other
                    }
                }
                _ => FieldProblem::Other,
            };
            let wanted = cx.show(&wanted);
            errors.push(mark_field_error(
                mark, ty_name, &what, &wanted, span, problem,
            ));
        }
        Ok(errors)
    }
}

/// The type that stops `value` having an instance of `interface`, if it has
/// none: the first of the types it is applied to that has none itself,
/// and so on inwards, or `value` when all of them have. So `List Colour`
/// answers `Colour`, the type to mark.
fn without_instance(
    cx: &mut Ctx,
    interface: DataId,
    value: &Value,
    field: bool,
) -> Result<Option<Value>> {
    // Inside a field's type, anything but a type applied or a function is
    // a parameter, which comes with its instance, or isn't a type.
    if !field && !matches!(value, Value::Data(..) | Value::Pi(..)) {
        return Ok(None);
    }
    let goal = Value::Data(interface, vec![value.clone()].into());
    match interfaces::findable(cx, &goal)? {
        Some(e) if e.kind == Kind::NoInstance => {}
        // Found, or an error that isn't about this type (an instance with
        // an error of its own), which checking the generated code reports.
        _ => return Ok(None),
    }
    if let Value::Data(_, args) = value {
        for arg in args.iter() {
            let arg = force(&cx.g(), arg.clone())?;
            if let Some(inner) = without_instance(cx, interface, &arg, false)? {
                return Ok(Some(inner));
            }
        }
    }
    Ok(Some(value.clone()))
}
