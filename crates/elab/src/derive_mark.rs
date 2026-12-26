//! The instance a mark asks for (`@[json] type T`, `Std.Json.Codec T`),
//! made at its own turn in the module's order.
//!
//! The module has a placeholder for it after the type, a signature without
//! equations made from the type's attributes (`marks::read`), which it
//! orders as the instance it stands for (`module.rs`, `instance_edges`). When its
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

use crate::marks::{self, FieldDefault, FieldKind, Fill, Held, Made, Mark, Marked, Member};
use stitchwort_core::registry::Builtin;
use stitchwort_core::value::{eval, force, unused};
use stitchwort_core::{DataId, Name, Sort, Term, Value};
use stitchwort_syntax::ast::{self, BinOp, Decl, Expr};
use stitchwort_syntax::{Diagnostic, Kind, Severity, Span};

use crate::attributes::{FieldProblem, mark_field_error, mark_no_number, mark_proof_error};
use crate::check::Ctx;
use crate::lint::MARK_UNUSED;
use crate::module::{Status, failed_name};
use crate::{Elaborator, Generated, Global, Result, interfaces};

/// The most steps taken to compute whether a field's default is read back
/// from its data. One that needs more is given to the reader as itself, which
/// is right for any default.
const DEFAULT_STEPS: u64 = 200_000;

/// Each default's [`Fill`], by the type's place in its group, the constructor
/// and the field.
type Fills = Vec<Vec<Vec<Fill>>>;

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
                // The fold asks the type's fields what they are; without one
                // that checked, it would only repeat the type's error.
                Some(d) if p.marked.mark.made == Made::Folded && self.marked_type_failed(p) => {
                    let failed = vec![(0, self.failed_global(p.marked.name()))];
                    found.extend(self.failed_marks(&[(p, d)], failed));
                }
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

    fn marked_type_failed(&self, p: &Placeholder) -> bool {
        let module = &self.unit.module;
        (module.marked.get(&p.index))
            .is_some_and(|marked| module.items[marked.ty].status == Status::Failed)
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
        let mut members: Vec<Member> = (group.iter())
            .map(|(p, d)| Member {
                marked: &p.marked,
                fields: self.field_kinds(*d, p.marked.mark, &types),
                fills: Vec::new(),
            })
            .collect();
        let mut generated = match marks::generate(&members) {
            Ok(generated) => generated,
            Err(errors) => return self.failed_marks(group, errors),
        };
        let mut errors = Vec::new();
        for (m, (p, d)) in group.iter().enumerate() {
            // The library's `field` says what it asks of a field's type.
            if p.marked.mark.made == Made::Folded {
                continue;
            }
            self.unit.module.item = Some(p.index);
            match self.mark_field_errors(*d, &members[m]) {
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
        for n in 0..generated.groups.len() {
            // The fields' descriptions are defined, which the defaults are
            // tried with; nothing made from the answer is yet.
            if n == generated.fields && !generated.defaults.is_empty() {
                match self.default_fills(group, &generated.defaults) {
                    Ok(None) => {}
                    Ok(Some(fills)) => {
                        for (member, fills) in members.iter_mut().zip(fills) {
                            member.fills = fills;
                        }
                        generated = marks::generate(&members)
                            .unwrap_or_else(|_| unreachable!("generated once already"));
                    }
                    Err((m, e)) => {
                        errors.push((m, e));
                        break;
                    }
                }
            }
            let definitions = &generated.groups[n];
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
                let errors = self.group(&[(p.index, p.decl, instance)], false);
                let folded = p.marked.mark.made == Made::Folded;
                found.extend(errors.into_iter().map(|(at, e)| {
                    let e = if folded { p.marked.field_error(e) } else { e };
                    (at, e)
                }));
            }
            if self.lints_on() {
                for (member, (p, _)) in members.iter().zip(group) {
                    let unused = marks_unused(member, &members);
                    found.extend(unused.into_iter().map(|hint| (p.index, hint)));
                }
            }
            found
        } else {
            self.failed_marks(group, errors)
        };
        self.clear_metas();
        self.present.nav = nav;
        found
    }

    /// How a reader is told each of `defaults`, by the type's place in
    /// `group`, the constructor and the field; `None` if each by its data.
    /// An error, which is running out of resources, is with its type's place.
    fn default_fills(
        &mut self,
        group: &[(&Placeholder, DataId)],
        defaults: &[FieldDefault],
    ) -> std::result::Result<Option<Fills>, (usize, Diagnostic)> {
        let mut fills: Fills = (group.iter())
            .map(|(_, d)| {
                (self.kernel.data(*d).ctors().iter())
                    .map(|ctor| vec![Fill::Data; ctor.fields.len()])
                    .collect()
            })
            .collect();
        let mut any = false;
        for default in defaults {
            let (p, d) = &group[default.member];
            self.unit.module.item = Some(p.index);
            self.clear_metas();
            let fill = self
                .default_fill(*d, &p.marked, default)
                .map_err(|e| (default.member, e))?;
            any |= fill != Fill::Data;
            fills[default.member][default.ctor][default.field] = fill;
        }
        Ok(any.then_some(fills))
    }

    fn default_fill(&mut self, d: DataId, marked: &Marked, default: &FieldDefault) -> Result<Fill> {
        let mark = marked.mark;
        let Some(Global::Data(interface)) = self.scope.get(mark.interface).map(|(g, _)| g) else {
            return Ok(Fill::Data);
        };
        // The constructor that means a key left out, if the field's type
        // has one.
        let left_out = {
            let ty = &self.kernel.data(d).ctors()[default.ctor].fields[default.field].1;
            match ty.strip_loc() {
                Term::Data(held, _) => (mark.left_out.iter())
                    .find(|(ty, _)| self.data_key(*held) == *ty)
                    .map(|(_, ctor)| *ctor),
                _ => None,
            }
        };
        let mut cx = Ctx::new(self, marked.at);
        bind_params(&mut cx, d, interface)?;
        if let Some(ctor) = left_out {
            let equation = Expr::Binary(
                BinOp::Eq,
                Box::new(Expr::Var(ast::Name {
                    text: ctor.to_string(),
                    span: marked.at,
                })),
                Box::new(default.value.clone()),
                marked.at,
            );
            if computes(&mut cx, &equation) {
                return Ok(Fill::Unsaid);
            }
        }
        Ok(if computes(&mut cx, &default.reads_back) {
            Fill::Data
        } else {
            Fill::Itself
        })
    }

    /// `error`, found in `decl`, with a note if `decl` states that every value
    /// of a marked type of the module is read back, and the type has a
    /// constructor for unknown words or tags: no proof of it can be found.
    pub(crate) fn explain_not_read_back(&self, decl: &Decl, error: Diagnostic) -> Diagnostic {
        let Decl::Signature {
            ty: Expr::App(law, subject),
            ..
        } = decl
        else {
            return error;
        };
        let (Expr::Var(law), Expr::Var(subject)) = (&**law, &**subject) else {
            return error;
        };
        if error.severity != Severity::Error {
            return error;
        }
        let of = |item: &crate::module::MarkedItem| {
            let marked = &item.marked;
            let named = marked.name().text == subject.text;
            Some((marked.mark, marked.other().filter(|_| named)?.clone()))
        };
        let Some((mark, other)) = self.unit.module.marked.values().find_map(of) else {
            return error;
        };
        let is_law = matches!(self.resolve_any(&law.text),
            crate::scope::Resolved::Found { key, .. } if key == mark.read_back);
        if !is_law {
            return error;
        }
        error
            .with_label(other.span, format!("marked `{}`", mark.other))
            .with_note(format!(
                "this has no proof: `{0}` can hold a word or tag that another constructor of \
                 `{1}` is written as, and that is read back as the other constructor. State it \
                 of a value whose `{0}` holds an unknown one, `Json.decode (Json.encode x) = Ok x` \
                 (docs/syntax.md, \"Marks\")",
                other.text, subject.text
            ))
    }

    /// The types `mark`'s attributes choose a codec for, by name.
    fn mark_numbers(&self, mark: &Mark) -> Vec<(&'static str, DataId)> {
        (mark.numbers().into_iter())
            .filter_map(|name| match self.scope.get(&format!("Std.{name}")) {
                Some((Global::Data(d), _)) => Some((name, d)),
                _ => None,
            })
            .collect()
    }

    /// What each field of each constructor of `d`, marked with `mark`, is,
    /// for `group`, the marked types that hold each other, `d` among them.
    fn field_kinds(&self, d: DataId, mark: &Mark, group: &[DataId]) -> Vec<Vec<FieldKind>> {
        let numbers = self.mark_numbers(mark);
        let number = |ty: &Term| {
            let Term::Data(d, _) = ty.strip_loc() else {
                return None;
            };
            numbers.iter().find(|(_, n)| n == d).map(|(name, _)| *name)
        };
        let data = self.kernel.data(d);
        let params = data.params().len();
        (data.ctors().iter())
            .map(|ctor| {
                (ctor.fields.iter().enumerate())
                    .map(|(k, (_, ty))| {
                        if !crate::records::described_field(ctor, k) {
                            FieldKind::Proof
                        } else if crate::derive::mentions_group(ty, group) {
                            FieldKind::Holds(self.held(ty, params, params + k, group))
                        } else if let Some(name) = number(ty) {
                            FieldKind::Number(name)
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
    /// whose type depends on another field, or one that says how numbers are
    /// written with none in its type to write.
    fn mark_field_errors(&mut self, d: DataId, member: &Member) -> Result<Vec<Diagnostic>> {
        let marked = member.marked;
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
        let params = self.kernel.data(d).params().len();
        {
            let g = &self.ev();
            let data = g.data(d);
            let union = data.ctors().len() > 1;
            for (c, ctor) in data.ctors().iter().enumerate() {
                for (k, (_, ty)) in ctor.fields.iter().enumerate() {
                    let Some(field) = written.get(c).and_then(|w| w.fields.get(k)) else {
                        continue;
                    };
                    let other = (written[c].attrs.iter()).find(|a| a.name.text == mark.other);
                    if let Some(other) = other {
                        let text = matches!(ty.strip_loc(), Term::Data(d, _)
                            if g.env.registry().is_data(Builtin::Text, *d));
                        if !text {
                            errors.push(
                                Diagnostic::error(
                                    "E-MARK-FIELD",
                                    format!(
                                        "`{}` can't be used on `{}`: its field `{}` isn't a `Text`",
                                        mark.other, ctor.name, field.name.text
                                    ),
                                )
                                .with_label(field.ty.span(), "not `Text`")
                                .with_label(other.span, "here")
                                .with_note(format!(
                                    "the field holds the word or tag that was read, whatever it \
                                     is, so its type is `Text`: `{} ({}: Text)`",
                                    ctor.name, field.name.text
                                )),
                            );
                        }
                        continue;
                    }
                    if !crate::records::described_field(ctor, k) {
                        continue;
                    }
                    let what = if union {
                        format!("`{}` of `{}`", field.name.text, ctor.name)
                    } else {
                        format!("`{}`", field.name.text)
                    };
                    if let Some(j) = (0..k).rev().find(|j| ty.mentions(k - 1 - j)) {
                        let earlier = &ctor.fields[j].0;
                        errors.push(
                            Diagnostic::error(
                                "E-MARK-FIELD",
                                format!(
                                    "`{ty_name}` can't be marked `@[{}]`: the type of its field \
                                     {what} depends on `{earlier}`, a field before it",
                                    mark.name
                                ),
                            )
                            .with_label(field.ty.span(), format!("depends on `{earlier}`"))
                            .with_label(marked.at, "marked here")
                            .with_note(
                                "a field's form is fixed by the type, so it can't follow from \
                                 another field's value",
                            )
                            .with_note(format!(
                                "where `{earlier}` only limits which values are allowed, give \
                                 `{0}` a type that stands alone and say the limit in a proof \
                                 field after it, which is checked when a value is read: `{{ \
                                 size: SafeNat, slot: SafeNat, fits: slot.value < size.value \
                                 }}`. Otherwise give the type its conversion by hand",
                                field.name.text
                            )),
                        );
                        continue;
                    }
                    // A number that names its codec asks for no instance,
                    // and a field that holds a type of the group calls the
                    // functions being made.
                    let chosen = (field.attrs.iter()).find(|a| mark.chooses_codec(&a.name.text));
                    match &member.fields[c][k] {
                        FieldKind::Number(_) if chosen.is_some() => continue,
                        FieldKind::Holds(_) => continue,
                        _ => {}
                    }
                    asks.push((
                        what,
                        field.ty.span(),
                        k,
                        ty.clone(),
                        chosen.map(|a| &a.name),
                    ));
                }
            }
        }
        let refused: Vec<(DataId, ast::Name)> = (self.unit.module.refused_marks.iter())
            .filter_map(|name| Some((self.declared_type(&name.text)?, name.clone())))
            .collect();
        // Asked as the generated code will: under the type's parameters,
        // each parameter that is a type with its own instance.
        let mut cx = Ctx::new(self, marked.at);
        bind_params(&mut cx, d, interface)?;
        // The fields that say how their numbers are written.
        let mut written = Vec::new();
        for (what, span, k, ty, chosen) in asks {
            // No earlier field is mentioned (above), so none has a value.
            let env: Vec<Value> = (cx.env[..params].iter().cloned())
                .chain((0..k).map(|_| unused()))
                .collect();
            let value = {
                let g = cx.g();
                force(&g, eval(&g, &env, &ty)?)?
            };
            let field = AskedField { what, span, value };
            let Some(chosen) = chosen else {
                errors.extend(field.error(&mut cx, marked, interface, &refused)?);
                continue;
            };
            // Asked without the numbers' codecs: a type that converts already
            // leaves the attribute nothing to say.
            let goal = Value::Data(interface, vec![field.value.clone()].into());
            if interfaces::findable(&mut cx, &goal)?.is_none() {
                let ty = cx.show(&field.value);
                errors.push(mark_no_number(mark, chosen, &field.what, &ty, span));
            } else {
                written.push(field);
            }
        }
        let numbers = cx.e.mark_numbers(mark);
        for (name, number) in numbers {
            let number = Value::Data(number, Vec::new().into());
            cx.bind_hidden(
                format!("%number%{name}").as_str().into(),
                Value::Data(interface, vec![number].into()),
            );
        }
        for field in written {
            errors.extend(field.error(&mut cx, marked, interface, &refused)?);
        }
        Ok(errors)
    }
}

/// Binds the parameters of the marked type `d` in `cx`, by name, and an
/// instance of `interface` for each that is a type.
fn bind_params(cx: &mut Ctx, d: DataId, interface: DataId) -> Result<()> {
    let params: Vec<(Name, Term)> = cx.e.kernel.data(d).params().to_vec();
    for (x, ty) in &params {
        let ty = cx.eval(ty)?;
        cx.bind(x, ty);
    }
    for (j, (_, ty)) in params.iter().enumerate() {
        if matches!(ty.strip_loc(), Term::Sort(Sort::Type(0))) {
            cx.bind_hidden(
                format!("%codec{j}").as_str().into(),
                Value::Data(interface, vec![cx.env[j].clone()].into()),
            );
        }
    }
    Ok(())
}

/// Whether `equation` is seen to hold by computing, within
/// [`DEFAULT_STEPS`]: `false` also where it doesn't check. It is tried on
/// the side: nothing it does is kept, and it takes nothing from the
/// declaration's own limits.
fn computes(cx: &mut Ctx, equation: &Expr) -> bool {
    let mut holds = false;
    let g = cx.g();
    let budget = &g.machine.budget;
    let limits = stitchwort_core::Limits {
        work: DEFAULT_STEPS,
        ..crate::assume::side_limits()
    };
    let tried = budget.aside(limits, || {
        crate::check::only_tested(cx, |cx| {
            crate::undo::transaction(cx, |cx| {
                let (ty, _) = crate::check::check_type(cx, equation)?;
                // Evaluated after the instances it goes through are found.
                cx.e.solve_ready_instances()?;
                let ty = cx.eval(&ty)?;
                if let Value::Eq(_, left, right) = force(&cx.g(), ty)? {
                    holds = cx.unify(&left, &right)?;
                }
                Ok(None::<()>)
            })
        })
    });
    if tried.is_err() {
        // It ran out, or found an error that ends elaboration, which the
        // generated code meets again if it is there too.
        crate::undo::recovered(cx);
        return false;
    }
    holds
}

/// A hint for each attribute of `member`'s fields that says how numbers are
/// written, on a field that holds a type of `group`: the field is written by
/// that type's own functions, which the attribute doesn't reach.
fn marks_unused(member: &Member, group: &[Member]) -> Vec<Diagnostic> {
    let marked = member.marked;
    let Decl::Data { ctors, .. } = &marked.decl else {
        unreachable!("a mark is on a data type")
    };
    let mut hints = Vec::new();
    for (ctor, kinds) in ctors.iter().zip(&member.fields) {
        for (field, kind) in ctor.fields.iter().zip(kinds) {
            let FieldKind::Holds(held) = kind else {
                continue;
            };
            let held = &group[held.member()].marked.name().text;
            for a in (field.attrs.iter()).filter(|a| marked.mark.chooses_codec(&a.name.text)) {
                hints.push(
                    Diagnostic::hint(
                        MARK_UNUSED,
                        format!("`{}` does nothing on `{}`", a.name.text, field.name.text),
                    )
                    .with_label(a.span, "changes nothing")
                    .with_label(
                        field.ty.span(),
                        format!(
                            "its numbers are in `{held}`, whose own fields say how they are written"
                        ),
                    )
                    .with_note(format!(
                        "remove it: each number in `{held}` has a form already, from the mark or \
                         the type of the field that holds it"
                    )),
                );
            }
        }
    }
    hints
}

/// A data field of a marked type, to be asked for its codec.
struct AskedField {
    /// The field as a message names it.
    what: String,
    /// Its type, and where that is written.
    span: Span,
    value: Value,
}

impl AskedField {
    /// The error for the field of `marked` if its type has no instance of
    /// `interface`, the mark's, in `cx`. `refused` is the types whose own
    /// mark has an error.
    fn error(
        &self,
        cx: &mut Ctx,
        marked: &Marked,
        interface: DataId,
        refused: &[(DataId, ast::Name)],
    ) -> Result<Option<Diagnostic>> {
        let mark = marked.mark;
        let Some((missing, wanted)) =
            without_instance(cx, interface, interface, &self.value, true)?
        else {
            return Ok(None);
        };
        // Its mark has an error, which is reported at the mark: this field
        // fails for it without another.
        if missing == interface
            && let Value::Data(held, _) = &wanted
            && let Some((_, name)) = refused.iter().find(|(d, _)| d == held)
        {
            return Ok(Some(failed_name(name)));
        }
        let library = |cx: &Ctx, held: DataId| cx.e.data_key(held).starts_with("Std.");
        let number = |cx: &Ctx, held: DataId| {
            (cx.e.mark_numbers(mark).into_iter()).find_map(|(name, d)| (d == held).then_some(name))
        };
        let is_key = matches!(
            cx.e.scope.get(mark.key.interface),
            Some((Global::Data(key), _)) if key == missing
        );
        let words = match &wanted {
            Value::Data(held, _) => interfaces::words_note(cx.e, missing, *held),
            _ => None,
        };
        let problem = match &wanted {
            Value::Data(held, _) if is_key && library(cx, *held) => FieldProblem::LibraryKey,
            Value::Data(held, args) if is_key => FieldProblem::Key {
                write: match words {
                    Some(_) => None,
                    None => Some(key_instance(cx, mark, missing, *held, args.is_empty())?),
                },
            },
            _ if is_key => FieldProblem::ParameterKey,
            _ if missing != interface => FieldProblem::Asked,
            Value::Pi(..) => FieldProblem::Function,
            Value::Data(held, args) => {
                if let Some(name) = number(cx, *held) {
                    FieldProblem::Number(name)
                } else if library(cx, *held) {
                    FieldProblem::Library
                } else if cx.e.has_written_instance(*held, interface) {
                    FieldProblem::Waits
                } else if args.is_empty() {
                    FieldProblem::Unmarked
                } else {
                    FieldProblem::Other
                }
            }
            _ => FieldProblem::Other,
        };
        let shown = cx.show(&wanted);
        // One that waits has an instance, only not yet.
        let words = words.filter(|_| problem != FieldProblem::Waits);
        let missing = cx.g().data(missing).name().to_string();
        let error = mark_field_error(
            mark,
            &marked.name().text,
            &self.what,
            &shown,
            &missing,
            self.span,
            problem,
        );
        Ok(Some(match words {
            Some(note) => error.with_note(note),
            None => error,
        }))
    }
}

/// The instance to write so that the data type `held` can be a map's key:
/// in full for a type without parameters (`plain`) that holds one value,
/// itself of a type that can be a key, and otherwise with its two functions
/// left open.
fn key_instance(
    cx: &mut Ctx,
    mark: &Mark,
    key: DataId,
    held: DataId,
    plain: bool,
) -> Result<String> {
    let name = cx.show(&Value::Data(held, Vec::new().into()));
    let shown = mark.key.interface.strip_prefix("Std.");
    let shown = shown.unwrap_or(mark.key.interface);
    let (make, via) = (mark.key.make, mark.key.via);
    let one = {
        let g = cx.g();
        let data = g.data(held);
        match data.ctors() {
            [ctor] if plain && ctor.fields.len() == 1 => {
                let (field, ty) = &ctor.fields[0];
                Some((field.to_string(), ctor.name.to_string(), eval(&g, &[], ty)?))
            }
            _ => None,
        }
    };
    if let Some((field, ctor, ty)) = one {
        let goal = Value::Data(key, vec![ty].into());
        if interfaces::findable(cx, &goal)?.is_none() {
            // A `new` type is built by its name, a record from its field.
            let build = if ctor == name {
                format!("({name} {field})")
            } else {
                format!("{{ {field} }}")
            };
            return Ok(format!(
                "instance {name}.jsonKey: {shown} {name} :=\n  {via} (.{field}) ({field} => Ok {build})"
            ));
        }
    }
    Ok(format!(
        "instance {name}.jsonKey: {shown} {name} :=\n  {make} (key => …) (text => …)"
    ))
}

/// What stops `value` having an instance of `wanted`, if it has none: the
/// interface and the type of the instance that is missing, which is the first
/// that the instance for `value`'s head asks for and that has none itself,
/// and so on inwards, or `wanted` and `value` when that instance is the one
/// missing. So `List Colour` answers `Colour`, the type to mark, and a map
/// with keys that can't be written answers the keys' interface and type.
/// `interface` is the mark's, which each parameter that is a type comes with.
///
/// Depth: one frame for each type inside another, which a field can compute
/// (`nest 5000`). `findable` is asked about each on the way in, and a search
/// that deep stops at the stack guard or its budget, which ends the walk.
fn without_instance(
    cx: &mut Ctx,
    interface: DataId,
    wanted: DataId,
    value: &Value,
    field: bool,
) -> Result<Option<(DataId, Value)>> {
    // Inside a field's type, anything but a type applied or a function is
    // a parameter, which comes with its instance, or isn't a type.
    if !field && wanted == interface && !matches!(value, Value::Data(..) | Value::Pi(..)) {
        return Ok(None);
    }
    let goal = Value::Data(wanted, vec![value.clone()].into());
    match interfaces::findable(cx, &goal)? {
        Some(e) if e.kind == Kind::NoInstance => {}
        // Found, or an error that isn't about this type (an instance with
        // an error of its own), which checking the generated code reports.
        _ => return Ok(None),
    }
    let asked = match (interfaces::prerequisites(cx, wanted, value)?, value) {
        (Some(asked), _) => asked,
        // No instance for its head to say what it asks for: a type it is
        // applied to that doesn't convert is said first. Not for a library
        // type, which can't be marked: whatever it holds (a pair's `Nat`),
        // it is what has to change.
        (None, Value::Data(d, args))
            if wanted == interface && !cx.e.data_key(*d).starts_with("Std.") =>
        {
            args.iter().map(|arg| (interface, arg.clone())).collect()
        }
        _ => Vec::new(),
    };
    for (wanted, ty) in asked {
        let ty = force(&cx.g(), ty)?;
        if let Some(inner) = without_instance(cx, interface, wanted, &ty, false)? {
            return Ok(Some(inner));
        }
    }
    Ok(Some((wanted, value.clone())))
}
