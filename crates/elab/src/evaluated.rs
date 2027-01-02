//! The value of an expression typed in, as running it would give it.
//!
//! While checking, some calls stay folded: of a definition with `decreasing`,
//! so that a goal shows `gcd a b` and not the fuel it recurses on, and of an
//! `opaque` one, whose body a proof may not use. A `match` on the first unfolds
//! it, so what is computed from one is right; but one that nothing takes apart,
//! the whole value or a part of it, is read back as the call (`halvings 1000`,
//! SW-9385). A program that runs unfolds both, so here they are unfolded
//! wherever there is data: under constructors, but not inside a function, a type
//! or a proof, nor an interface's dictionary, which its name says best.

use std::rc::Rc;

use stitchwort_core::value::{Elim, Head, Shared};
use stitchwort_core::value::{
    call_args, eval, force, is_folded, proof_field, quot_mk_rep, quot_value, unfold_folded,
    unfold_folded_head,
};
use stitchwort_core::{
    BigUint, DataId, DefId, Ev, ProofMark, QuotForm, ResourceError, Sort, Term, Value,
};
use stitchwort_syntax::Span;

use crate::Elaborator;
use crate::check::Ctx;

type Computing<T> = std::result::Result<T, ResourceError>;

/// A value, and the first part of it that stays uncomputed, if one does.
pub(crate) struct Computed {
    pub(crate) value: Value,
    pub(crate) left: Option<Value>,
}

/// What is to be done for a value, by an explicit stack: a list is as deep as it
/// is long.
enum Step {
    Compute(Value),
    /// The constructor again, its fields but the proofs computed.
    Ctor(DataId, usize, Vec<Value>),
    /// So much more than what is computed.
    Add(Rc<BigUint>),
    /// The quotient's value again, its representative computed.
    Quotient(Vec<Value>, ProofMark),
}

/// What a call stuck on nothing but its own head is.
enum Call {
    Data,
    Dictionary,
    /// A function, a type or a proof.
    Other,
}

impl Elaborator {
    /// Whether a value of type `ty` is data: no function, type, proof or
    /// dictionary.
    pub(crate) fn is_data_type(&self, ty: &Value, span: Span) -> crate::Result<bool> {
        let cx = Ctx::new(self, span);
        Ok(match force(&cx.g(), ty.clone())? {
            Value::Pi(..) | Value::Sort(_) => false,
            Value::Data(d, _) if self.is_interface(d) => false,
            ty => !crate::patlet::proposition(&cx, &ty)?,
        })
    }

    /// The closed `term`, which is data, computed as a run computes it.
    pub(crate) fn computed(&self, term: &Term) -> Computing<Computed> {
        let g = &self.ev();
        let opaque = (self.kernel.env.defs().iter().enumerate())
            .filter(|(_, def)| def.opaque())
            .map(|(id, _)| DefId(id))
            .collect();
        let _seen = (self.attempt.store).open_only(&g.machine.transparent, opaque);
        let budget = &g.machine.budget;
        let mut steps = vec![Step::Compute(eval(g, &[], term)?)];
        let mut done: Vec<Value> = Vec::new();
        let mut left = None;
        let mut nodes = 0;
        while let Some(step) = steps.pop() {
            budget.step()?;
            nodes += 1;
            if nodes > budget.size_limit() {
                return Err(ResourceError::Size(budget.size_limit()));
            }
            match step {
                Step::Compute(value) => match self.unfolded(g, value)? {
                    Value::Ctor(d, c, fields) if !fields.is_empty() => {
                        steps.push(Step::Ctor(d, c, fields.to_vec()));
                        for (k, field) in fields.iter().enumerate() {
                            if !proof_field(g, d, c, k) {
                                steps.push(Step::Compute(field.clone()));
                            }
                        }
                    }
                    Value::NatAdd(k, rest) => {
                        steps.push(Step::Add(k));
                        steps.push(Step::Compute((*rest).clone()));
                    }
                    value => {
                        if let Value::Neutral(Head::Quot(QuotForm::Mk, mark), spine) = &value
                            && let Some(rep) = quot_mk_rep(&value)
                        {
                            let args = call_args(spine).into_iter().map(|(arg, _)| arg);
                            steps.push(Step::Quotient(args.collect(), *mark));
                            steps.push(Step::Compute(rep.clone()));
                            continue;
                        }
                        if left.is_none() && matches!(self.stuck_call(g, &value)?, Some(Call::Data))
                        {
                            left = Some(value.clone());
                        }
                        done.push(value);
                    }
                },
                Step::Ctor(d, c, mut fields) => {
                    // The last field was computed first.
                    for (k, field) in fields.iter_mut().enumerate() {
                        if !proof_field(g, d, c, k)
                            && let Some(value) = done.pop()
                        {
                            *field = value;
                        }
                    }
                    // By evaluation, which makes a number of a number's
                    // successor, and a text of its characters.
                    let n = fields.len();
                    let again = Term::ctor(d, c, (0..n).map(|k| Term::Var(n - 1 - k)).collect());
                    done.push(eval(g, &fields, &again)?);
                }
                Step::Add(k) => {
                    let sum = match done.pop() {
                        Some(Value::Nat(n)) => Value::Nat(Rc::new(&*n + &*k)),
                        Some(rest) => Value::NatAdd(k, Shared::new(rest)),
                        None => continue,
                    };
                    done.push(sum);
                }
                Step::Quotient(mut args, mark) => {
                    if let (Some(rep), Some(value)) = (args.get_mut(2), done.pop()) {
                        *rep = value;
                    }
                    done.push(quot_value(QuotForm::Mk, args, mark));
                }
            }
        }
        let value = done.pop().unwrap_or(Value::Refl);
        Ok(Computed { value, left })
    }

    /// `value` with the folded calls at its head unfolded.
    fn unfolded(&self, g: &Ev, value: Value) -> Computing<Value> {
        let mut value = force(g, value)?;
        loop {
            if matches!(self.stuck_call(g, &value)?, Some(Call::Dictionary)) {
                return Ok(value);
            }
            let next = if is_folded(g, &value) {
                unfold_folded(g, &value)?
            } else {
                unfold_folded_head(g, &value)?
            };
            match next {
                Some(next) => value = force(g, next)?,
                None => return Ok(value),
            }
        }
    }

    /// What `value` is, if it is a call that isn't computed.
    fn stuck_call(&self, g: &Ev, value: &Value) -> Computing<Option<Call>> {
        let Value::Neutral(head, spine) = value else {
            return Ok(None);
        };
        // A value moved along an equation whose proof is an axiom's: what is
        // at the head is the proof.
        if spine
            .iter()
            .any(|elim| matches!(elim, Elim::J { result, .. } if *result != ProofMark::Proof))
        {
            return Ok(Some(Call::Data));
        }
        let id = match head {
            Head::Def(id) => *id,
            Head::Quot(QuotForm::Lift, _) => return Ok(Some(Call::Data)),
            _ => return Ok(None),
        };
        if g.def(id).proof() {
            return Ok(Some(Call::Other));
        }
        let mut ty = eval(g, &[], g.def(id).ty())?;
        for elim in spine.iter() {
            let (Elim::App(arg, _), Value::Pi(_, _, _, result, _)) = (elim, force(g, ty)?) else {
                return Ok(Some(Call::Data));
            };
            ty = result.apply(g, arg.clone())?;
        }
        Ok(Some(match force(g, ty)? {
            Value::Pi(..) | Value::Sort(_) => Call::Other,
            Value::Data(d, _) if self.is_interface(d) => Call::Dictionary,
            Value::Data(d, _) if g.data(d).sort() == Sort::Prop => Call::Other,
            Value::Eq(..) => Call::Other,
            _ => Call::Data,
        }))
    }
}
