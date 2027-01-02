//! Which propositions a decision procedure can't decide, told from their outer
//! forms before its parameters are made unknowns and anything is unified or
//! searched for (`auto::instantiate`).
//!
//! The search tries every procedure in scope on every goal. Most are refused at
//! the head (`a ∧ b` against `x = y`), but the unifier takes a function type's
//! domain before its codomain: a procedure for `∀ x => List.Mem x xs → p x`
//! solved an unknown with the whole of `big` in `big → False` before the `False`
//! refused it (SW-9438).

use std::cell::OnceCell;
use std::rc::Rc;

use stitchwort_core::registry::Builtin;
use stitchwort_core::value::force;
use stitchwort_core::{DataId, DefId, Ev, Value};

use crate::check::{Ctx, Result};
use crate::unify::{Rigid, rigid_head};

/// What is known of a proposition, or of a type in it, whatever the
/// procedure's parameters stand for.
pub(crate) enum Form {
    /// Nothing: a parameter, or something that computes once one is known.
    Any,
    Pi(Box<Form>, Box<Form>),
    /// A data type, with its arguments' forms.
    Data(DataId, Vec<Form>),
    /// An equation, with its type's form.
    Eq(Box<Form>),
    Sort,
    /// A function in a data type's argument (`∃`'s), with its body's form.
    Lam(Box<Form>),
}

/// How far into a proposition its form is told.
const DEPTH: usize = 4;

/// A proposition to decide, with its outer layer once a procedure asks.
pub(crate) struct Goal<'v> {
    pub(crate) prop: &'v Value,
    outer: OnceCell<Value>,
}

impl<'v> Goal<'v> {
    pub(crate) fn new(prop: &'v Value) -> Goal<'v> {
        Goal {
            prop,
            outer: OnceCell::new(),
        }
    }

    /// Whether the decision procedure `id` may decide this: `false` only where
    /// unifying what it decides with this fails whatever the unknowns are.
    pub(crate) fn may_be_decided_by(&self, cx: &Ctx, id: DefId) -> Result<bool> {
        let form = decided(cx, id)?;
        if matches!(*form, Form::Any) {
            return Ok(true);
        }
        let outer = match self.outer.get() {
            Some(outer) => outer,
            None => {
                let value = force(&cx.u(), self.prop.clone())?;
                self.outer.get_or_init(|| value)
            }
        };
        fits(&cx.g(), cx.level(), &form, outer)
    }
}

/// The form of what `id` decides, remembered
/// ([`crate::state::Caches::decided_forms`]), read and counted as
/// `auto::result_head` is.
fn decided(cx: &Ctx, id: DefId) -> Result<Rc<Form>> {
    let e = cx.e;
    crate::reads::note_row(stitchwort_core::globals::HashKey::Def(id));
    if let Some(form) = e.caches.decided_forms.borrow().get(&id) {
        return Ok(form.clone());
    }
    let paused = e.kernel.env.pause_reads();
    let saved = crate::reads::take();
    let budget = &e.kernel.machine.budget;
    let form = budget.unseen(budget.limits(), || decided_unrecorded(&cx.g(), id));
    if let Some(saved) = saved {
        crate::reads::resume(saved);
    }
    e.kernel.env.resume_reads(paused);
    let form = Rc::new(form?);
    (e.caches.decided_forms.borrow_mut()).insert(id, form.clone());
    Ok(form)
}

fn decided_unrecorded(g: &Ev, id: DefId) -> Result<Form> {
    let mut ty = force(g, g.def(id).ty_value().clone())?;
    let mut level = 0;
    while let Value::Pi(_, _, _, cod, binder) = &ty {
        ty = force(g, cod.open(g, level, binder)?)?;
        level += 1;
    }
    match &ty {
        Value::Data(d, args) if Some(*d) == g.env.registry().data(Builtin::Decidable) => {
            form_of(g, level, &args[0], DEPTH)
        }
        _ => Ok(Form::Any),
    }
}

/// The form of `value`, in a context of `level` variables, the procedure's
/// parameters among them, `depth` layers deep.
///
/// Depth: `depth` counts down, from [`DEPTH`].
fn form_of(g: &Ev, level: usize, value: &Value, depth: usize) -> Result<Form> {
    if depth == 0 {
        return Ok(Form::Any);
    }
    Ok(match force(g, value.clone())? {
        Value::Pi(_, _, dom, cod, binder) => Form::Pi(
            Box::new(form_of(g, level, &dom, depth - 1)?),
            Box::new(form_of(
                g,
                level + 1,
                &cod.open(g, level, binder)?,
                depth - 1,
            )?),
        ),
        Value::Data(d, args) => {
            let mut forms = Vec::with_capacity(args.len());
            for arg in args.iter() {
                forms.push(form_of(g, level, arg, depth - 1)?);
            }
            Form::Data(d, forms)
        }
        Value::Eq(ty, ..) => Form::Eq(Box::new(form_of(g, level, &ty, depth - 1)?)),
        Value::Sort(_) => Form::Sort,
        Value::Lam(_, _, body, binder) => {
            match form_of(g, level + 1, &body.open(g, level, binder)?, depth - 1)? {
                Form::Any => Form::Any,
                body => Form::Lam(Box::new(body)),
            }
        }
        _ => Form::Any,
    })
}

/// Whether `value`, in a context of `level` variables, may be of `form`. Only
/// what `form` tells is computed, an outer layer before those inside it.
///
/// Depth: as deep as `form`, at most [`DEPTH`].
fn fits(g: &Ev, level: usize, form: &Form, value: &Value) -> Result<bool> {
    if matches!(form, Form::Any) {
        return Ok(true);
    }
    let value = force(g, value.clone())?;
    Ok(match (form, &value) {
        (Form::Pi(dom, cod), Value::Pi(_, _, d, c, binder)) => {
            fits(g, level, dom, d)?
                && (matches!(**cod, Form::Any)
                    || fits(g, level + 1, cod, &c.open(g, level, binder)?)?)
        }
        (Form::Data(d, forms), Value::Data(e, args)) => {
            if d != e || forms.len() != args.len() {
                return Ok(false);
            }
            for (form, arg) in forms.iter().zip(args.iter()) {
                if !fits(g, level, form, arg)? {
                    return Ok(false);
                }
            }
            true
        }
        (Form::Eq(form), Value::Eq(ty, ..)) => fits(g, level, form, ty)?,
        (Form::Lam(form), Value::Lam(_, _, body, binder)) => {
            fits(g, level + 1, form, &body.open(g, level, binder)?)?
        }
        (Form::Any | Form::Lam(_), _) => true,
        // A head that no unknown's solution changes, and another one. Not an
        // opaque definition's: the procedure may be declared where its body
        // is seen, and its form was told from that.
        _ => match rigid_head(g, &value) {
            None | Some(Rigid::Opaque(_)) => true,
            Some(head) => head == form.head(),
        },
    })
}

impl Form {
    /// The head that a value of this form has: not asked of [`Form::Any`]
    /// and [`Form::Lam`], which aren't a type's.
    fn head(&self) -> Rigid {
        match self {
            Form::Pi(..) => Rigid::Pi,
            Form::Data(d, _) => Rigid::Data(*d),
            Form::Eq(_) => Rigid::Eq,
            Form::Sort => Rigid::Sort,
            Form::Any | Form::Lam(_) => unreachable!("not a type"),
        }
    }
}
