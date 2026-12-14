//! A `J` given something that isn't a proof (SW-6958). Only an ill-typed
//! term has one, which the kernel never evaluates; but the elaborator
//! evaluates terms before the kernel checks them, and unification's
//! first-order rule can solve an unknown whose type it doesn't know with a
//! value of another type. There is no value for such a `J` to be stuck as,
//! so evaluation ends with [`ResourceError::IllTyped`] in both evaluators,
//! not a panic, and the error reads as a Stitchwort bug.

use crate::common::*;
use std::rc::Rc;
use stitchwort_core::value::eval;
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
