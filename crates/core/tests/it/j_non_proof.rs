//! A `J` given something that isn't a proof (SW-6958). Only an ill-typed
//! term has one, which the kernel never evaluates; but the elaborator
//! evaluates terms before the kernel checks them, and unification's
//! first-order rule can solve an unknown whose type it doesn't know with a
//! value of another type. There is no value for such a `J` to be stuck as,
//! so evaluation ends with [`ResourceError::IllTyped`] in both evaluators,
//! not a panic, and the error reads as a Stitchwort bug.

use crate::common::*;
use std::cell::RefCell;
use std::rc::Rc;
use stitchwort_core::ev::{Ev, Metas};
use stitchwort_core::value::{conv, eval, force};
use stitchwort_core::{ProofMark, ResourceError, Term, Value, reference};
use stitchwort_syntax::Diagnostic;

/// `J (y q => Nat) 0 v0`, with `v0` to be bound to a number.
fn cast(p: &Prelude) -> Term {
    Term::J(
        Rc::new(lam("y", lam("q", p.nat_ty()))),
        Rc::new(p.num(0)),
        Rc::new(v(0)),
        ProofMark::NotProof,
    )
}

#[test]
fn a_j_on_a_number_is_an_ill_typed_error_in_both_evaluators() {
    let p = Prelude::new();
    let g = p.g.ev();
    let env: Vec<Value> = vec![eval(&g, &[], &p.num(7)).unwrap()];
    let machine = eval(&g, &env, &cast(&p));
    assert_eq!(machine.err(), Some(ResourceError::IllTyped));
    let refr = reference::eval(&g, &env, &cast(&p));
    assert_eq!(refr.err(), Some(ResourceError::IllTyped));
}

/// One metavariable, `?0`, with the solution the test gives it.
struct One(RefCell<Option<Value>>);

impl Metas for One {
    fn solution(&self, _m: usize) -> Option<Value> {
        self.0.borrow().clone()
    }
    fn epoch(&self) -> u64 {
        1
    }
}

/// The spine paths: `J` stuck on `?0`, then `?0` solved with a number. Forcing
/// replays the `J` on the solution (the machine's `ReplayElim`, the
/// reference's `apply_spine`).
#[test]
fn a_j_stuck_on_an_unknown_solved_with_a_number_is_ill_typed() {
    let p = Prelude::new();
    let metas = One(RefCell::new(None));
    let g = Ev {
        metas: &metas,
        ..p.g.ev()
    };
    let unknown = Term::J(
        Rc::new(lam("y", lam("q", p.nat_ty()))),
        Rc::new(p.num(0)),
        Rc::new(Term::Meta(0)),
        ProofMark::NotProof,
    );
    let stuck = eval(&g, &[], &unknown).unwrap();
    let refr_stuck = reference::eval(&g, &[], &unknown).unwrap();
    assert!(matches!(stuck, Value::Neutral(..)), "{stuck:?}");
    assert!(matches!(refr_stuck, Value::Neutral(..)), "{refr_stuck:?}");
    *metas.0.borrow_mut() = Some(eval(&g, &[], &p.num(7)).unwrap());
    assert_eq!(force(&g, stuck).err(), Some(ResourceError::IllTyped));
    assert_eq!(
        reference::force(&g, refr_stuck).err(),
        Some(ResourceError::IllTyped)
    );
}

/// Rule K comes first: a `J` into data whose ends are equal never looks at
/// its proof, so it computes to its base even when the proof is a number.
#[test]
fn rule_k_computes_a_j_whose_proof_is_a_number() {
    let p = Prelude::new();
    let g = p.g.ev();
    let ends = eq(Some(p.nat_ty()), p.num(3), p.num(3));
    let cast = Term::J(
        Rc::new(lam("y", lam("q", p.nat_ty()))),
        Rc::new(p.num(5)),
        Rc::new(Term::Ann(Rc::new(v(0)), Rc::new(ends))),
        ProofMark::NotProof,
    );
    let env = vec![eval(&g, &[], &p.num(7)).unwrap()];
    let five = eval(&g, &[], &p.num(5)).unwrap();
    let machine = eval(&g, &env, &cast).unwrap();
    assert!(conv(&g, 1, &machine, &five).unwrap(), "{machine:?}");
    let refr = reference::eval(&g, &env, &cast).unwrap();
    assert!(reference::conv(&g, 1, &refr, &five).unwrap(), "{refr:?}");
}

/// A running program with an ill-typed `J` is a compiler bug: it fails
/// loudly, as a `case` given another type's constructor does.
#[test]
#[should_panic(expected = "internal error: J applied to")]
fn a_running_program_with_a_j_on_a_number_panics() {
    let p = Prelude::new();
    let g = p.g.ev();
    let env = vec![eval(&g, &[], &p.num(7)).unwrap()];
    let _running = g.machine.erasure.running();
    let _ = eval(&g, &env, &cast(&p));
}

/// The reference's twin of the test above.
#[test]
#[should_panic(expected = "internal error: J applied to a non-proof")]
fn a_running_program_with_a_j_on_a_number_panics_in_the_reference() {
    let p = Prelude::new();
    let g = p.g.ev();
    let env = vec![eval(&g, &[], &p.num(7)).unwrap()];
    let _running = g.machine.erasure.running();
    let _ = reference::eval(&g, &env, &cast(&p));
}

#[test]
fn the_ill_typed_error_reads_as_a_stitchwort_bug() {
    let d = Diagnostic::from(ResourceError::IllTyped);
    assert_eq!(d.code, "E-INTERNAL");
    assert!(!d.is_resource(), "not reported as running out");
    assert!(ResourceError::is_ill_typed_message(&d.message));
    assert!(d.message.contains("wrong type"), "{}", d.message);
    assert!(
        d.notes.iter().any(|n| n.contains("bug in Stitchwort")),
        "{:?}",
        d.notes
    );
    assert!(!ResourceError::is_ill_typed_message(
        &Diagnostic::from(ResourceError::Work).message
    ));
}
