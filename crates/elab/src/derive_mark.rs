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
//! anything is generated, so that the error is about the field. Which of
//! the module's marked types hold each other is read from the checked types
//! too: those are generated for together.
//!
//! The functions are generated as source and checked as any definition,
//! like the derived `Show` (`derive_show.rs`); navigation is told nothing
//! about them, since none of it is in the file.

use std::rc::Rc;

use stitchwort_core::registry::Builtin;
use stitchwort_core::value::{eval, force, unused};
use stitchwort_core::{DataId, Name, Sort, Term, Value};
use stitchwort_syntax::ast::{self, Decl};
use stitchwort_syntax::marks::{self, FieldKind, Held, Marked, Member};
use stitchwort_syntax::{Diagnostic, Kind, Span};

use crate::attributes::{FieldProblem, mark_field_error, mark_proof_error};
use crate::check::Ctx;
use crate::module::{Status, failed_name, unparsed_body};
use crate::{Elaborator, Generated, Global, Result, interfaces};

/// A placeholder of the module for the instance a mark asks for.
pub(crate) struct Placeholder<'a> {
    /// The module's item.
    pub index: usize,
    pub decl: &'a Decl,
    pub marked: Rc<Marked>,
}

impl Elaborator {
    /// Checks the instances the marks of `placeholders` ask for, in their
    /// place: one, or those that the module's order found may need each
    /// other. The errors found, each with its item.
    pub(crate) fn marked_instances(
        &mut self,
        placeholders: &[Placeholder],
    ) -> Vec<(usize, Diagnostic)> {
        let mut found = Vec::new();
        let mut types = Vec::new();
        for p in placeholders {
            self.unit.module.item = Some(p.index);
            match self.declared_type(&p.marked.name().text) {
                Some(d) => types.push((p, d)),
                // The type has an error of its own: checking the
                // placeholder's signature, which names it, says so as any
                // use of it would.
                None => {
                    let errors = self.group(&[(p.index, p.decl, &[])], false);
                    // The signature repeats the type's parameters, so it can
                    // fail with the type's own error: it only waits for the
                    // type then.
                    let type_failed = (self.unit.module.items[p.index].deps.iter())
                        .any(|dep| self.unit.module.items[dep.item].status == Status::Failed);
                    if type_failed && !errors.is_empty() {
                        found.push((p.index, self.failed_global(p.marked.name())));
                    } else {
                        found.extend(errors);
                    }
                }
            }
        }
        for group in self.holding_each_other(&types) {
            found.extend(self.marked_group(&group));
        }
        found
    }

    /// `types` in groups that hold each other, by the types of the data in
    /// their fields, each group after those it holds.
    fn holding_each_other<'a>(
        &self,
        types: &[(&'a Placeholder<'a>, DataId)],
    ) -> Vec<Vec<(&'a Placeholder<'a>, DataId)>> {
        let holds: Vec<Vec<usize>> = (types.iter())
            .map(|(_, d)| {
                (types.iter().enumerate())
                    .filter(|(_, (_, held))| {
                        (self.kernel.data(*d).ctors().iter())
                            .flat_map(|ctor| ctor.fields.iter().zip(&ctor.field_sorts))
                            .any(|((_, ty), sort)| {
                                *sort != Sort::Prop && crate::derive::mentions_group(ty, &[*held])
                            })
                    })
                    .map(|(j, _)| j)
                    .collect()
            })
            .collect();
        crate::module::tarjan(&holds)
            .into_iter()
            .map(|mut group| {
                group.sort_unstable();
                group.into_iter().map(|i| types[i]).collect()
            })
            .collect()
    }

    /// Checks the instances of marked types that hold each other, or of one
    /// alone.
    fn marked_group(&mut self, group: &[(&Placeholder, DataId)]) -> Vec<(usize, Diagnostic)> {
        let types: Vec<DataId> = group.iter().map(|(_, d)| *d).collect();
        let members: Vec<Member> = (group.iter())
            .map(|(p, d)| Member {
                marked: &p.marked,
                fields: self.field_kinds(*d, &types),
            })
            .collect();
        let generated = match marks::generate(&members) {
            Ok(generated) => generated,
            Err(errors) => return self.failed_marks(group, errors),
        };
        let mut errors = Vec::new();
        for (m, (p, d)) in group.iter().enumerate() {
            self.unit.module.item = Some(p.index);
            match self.mark_field_errors(*d, &p.marked, &types) {
                Ok(found) => errors.extend(found.into_iter().map(|e| (m, e))),
                Err(e) => errors.push((m, e)),
            }
        }
        if !errors.is_empty() {
            return self.failed_marks(group, errors);
        }
        self.flush_navigation();
        let nav = self.present.nav.take();
        let reader = generated.groups.len().saturating_sub(1);
        for (n, definitions) in generated.groups.iter().enumerate() {
            self.clear_metas();
            let checked: Vec<Generated> = (definitions.iter())
                .map(|d| Generated {
                    item: Some(group[d.member].0.index),
                    signature: &d.signature,
                    equations: &d.equations,
                })
                .collect();
            if let Err(e) = self.definitions_of(&checked) {
                let m = (group.iter())
                    .position(|(p, _)| Some(p.index) == self.unit.module.item)
                    .unwrap_or(0);
                // The reader is where a proof field is decided again.
                let e = if n == reader && e.kind == Kind::NoInstance {
                    let marked = &group[m].0.marked;
                    mark_proof_error(marked.mark, &marked.name().text, &e)
                } else {
                    e
                };
                errors.push((m, e));
                break;
            }
        }
        let found = if errors.is_empty() {
            let mut found = Vec::new();
            for ((p, _), instance) in group.iter().zip(&generated.instances) {
                self.clear_metas();
                found.extend(self.group(&[(p.index, p.decl, instance)], false));
            }
            found
        } else {
            self.failed_marks(group, errors)
        };
        self.clear_metas();
        self.present.nav = nav;
        found
    }

    /// What each field of each constructor of `d` is, for `group`, the
    /// marked types that hold each other, `d` among them.
    fn field_kinds(&self, d: DataId, group: &[DataId]) -> Vec<Vec<FieldKind>> {
        let data = self.kernel.data(d);
        let params = data.params().len();
        (data.ctors().iter())
            .map(|ctor| {
                (ctor.fields.iter().zip(&ctor.field_sorts).enumerate())
                    .map(|(k, ((_, ty), sort))| {
                        if *sort == Sort::Prop {
                            FieldKind::Proof
                        } else if crate::derive::mentions_group(ty, group) {
                            FieldKind::Holds(self.held(ty, params, params + k, group))
                        } else {
                            FieldKind::Data
                        }
                    })
                    .collect()
            })
            .collect()
    }

    /// How `ty`, which mentions a type of `group`, holds it, under `depth`
    /// variables of which the outermost `params` are the parameters.
    ///
    /// Depth: one frame for each list or option around it, as written.
    fn held(&self, ty: &Term, params: usize, depth: usize, group: &[DataId]) -> Held {
        let other = || {
            let m = (group.iter())
                .position(|d| crate::derive::mentions_group(ty, &[*d]))
                .expect("a type of the group is mentioned");
            Held::Other(m)
        };
        let Term::Data(d, args) = ty.strip_loc() else {
            return other();
        };
        if let Some(m) = group.iter().position(|x| x == d) {
            let same = args.len() == params
                && (args.iter().enumerate())
                    .all(|(j, a)| matches!(a.strip_loc(), Term::Var(i) if *i == depth - 1 - j));
            return if same {
                Held::Member(m)
            } else {
                Held::Other(m)
            };
        }
        let registry = self.kernel.env.registry();
        let wrap = if registry.is_data(Builtin::List, *d) {
            Held::List
        } else if registry.is_data(Builtin::Option, *d) {
            Held::Option
        } else {
            return other();
        };
        wrap(Box::new(self.held(&args[0], params, depth, group)))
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

    /// The errors of marks whose instances can't be made, each with its
    /// place in `group`. The instances are still declared, as ones whose
    /// bodies have an error, so that what converts the types waits for them
    /// instead of being told that they have no mark.
    fn failed_marks(
        &mut self,
        group: &[(&Placeholder, DataId)],
        errors: Vec<(usize, Diagnostic)>,
    ) -> Vec<(usize, Diagnostic)> {
        let mut found = Vec::new();
        for (m, (p, _)) in group.iter().enumerate() {
            let mut bodiless = p.decl.clone();
            if let Decl::Signature { syntax_error, .. } = &mut bodiless {
                *syntax_error = Some(p.marked.at);
            }
            self.clear_metas();
            // Its one error is that it has no body, for which `errors` stand.
            self.group(&[(p.index, &bodiless, &[])], false);
            // One with no error of its own fails for the first that has.
            if !errors.iter().any(|(at, _)| *at == m) {
                let cause = &group[errors[0].0].0.marked;
                let cause = ast::Name {
                    text: cause.name().text.clone(),
                    span: p.marked.at,
                };
                found.push((p.index, failed_name(&cause)));
            }
        }
        found.extend(errors.into_iter().map(|(m, e)| (group[m].0.index, e)));
        found
    }

    /// An error for each field of the marked type `d` that can't convert:
    /// a data field whose type has no instance of the mark's interface, or
    /// whose type depends on another field. `group` is the marked types that
    /// hold each other, `d` among them.
    fn mark_field_errors(
        &mut self,
        d: DataId,
        marked: &Marked,
        group: &[DataId],
    ) -> Result<Vec<Diagnostic>> {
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
                    // and one that holds a type of the group calls the
                    // functions being made.
                    if (field.attrs.iter()).any(|a| mark.chooses_codec(&a.name.text))
                        || crate::derive::mentions_group(ty, group)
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
                    } else if cx.e.has_written_instance(*held, interface) {
                        FieldProblem::Waits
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
///
/// Depth: one frame for each type inside another, as the field is written.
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
