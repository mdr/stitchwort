//! The edges of `def_call` (SW-6505, SW-7229): a definition applied to
//! several arguments is one call up to eight arguments and its arity, a
//! partial call completes later, and a running program erases a non-quick
//! argument to an erased parameter.

use crate::common::*;
use stitchwort_core::check::infer_closed;
use stitchwort_core::value::{apply, eval, quote};
use stitchwort_core::{DefId, Kernel, Term};

fn nat_value(term: &Term) -> Option<usize> {
    match term.strip_loc() {
        Term::Ctor(_, 0, _) => Some(0),
        Term::Ctor(_, 1, args) => nat_value(&args[0]).map(|n| n + 1),
        _ => None,
    }
}

/// Checks a closed term with the kernel and normalises it.
fn normalise(g: &Kernel, term: &Term) -> Term {
    let (term, _) = infer_closed(&g.ev(), term, span()).expect("term checks");
    quote(&g.ev(), 0, &eval(&g.ev(), &[], &term).unwrap()).unwrap()
}

/// Defines `name : Nat -> ... -> Nat` (`arity` parameters) as the sum of its
/// parameters.
fn define_sum(p: &mut Prelude, name: &str, arity: usize) -> DefId {
    let ty = (0..arity).fold(p.nat_ty(), |acc, _| arrow(p.nat_ty(), acc));
    let mut body = v(0);
    for ix in 1..arity {
        body = p.plus(v(ix), body);
    }
    let body = (0..arity).fold(body, |body, _| lam("x", body));
    define(&mut p.g, name, ty, body).expect("sum definition")
}

fn nums(p: &Prelude, from: usize, count: usize) -> Vec<Term> {
    (from..from + count).map(|n| p.num(n)).collect()
}

#[test]
fn a_call_of_eight_and_of_nine_arguments_has_the_expected_value() {
    let mut p = Prelude::new();
    let f8 = define_sum(&mut p, "sum8", 8);
    let eight = nums(&p, 1, 8);
    let result = normalise(&p.g, &app(Term::Def(f8), eight));
    assert_eq!(nat_value(&result), Some(36));

    let f9 = define_sum(&mut p, "sum9", 9);
    let nine = nums(&p, 1, 9);
    let result = normalise(&p.g, &app(Term::Def(f9), nine));
    assert_eq!(nat_value(&result), Some(45));
}

#[test]
fn a_partial_call_of_three_is_completed_later() {
    let mut p = Prelude::new();
    let f8 = define_sum(&mut p, "sum8", 8);
    let args = nums(&p, 1, 8);
    let g = p.g.ev();
    let partial = eval(&g, &[], &app(Term::Def(f8), args[..3].to_vec())).unwrap();
    let completed = args[3..].iter().try_fold(partial, |value, arg| {
        let arg = eval(&g, &[], arg).unwrap();
        apply(&g, value, arg)
    });
    let result = quote(&g, 0, &completed.unwrap()).unwrap();
    assert_eq!(nat_value(&result), Some(36));
}

#[test]
fn a_running_program_erases_a_non_quick_argument_to_an_erased_parameter() {
    let mut p = Prelude::new();
    let nat_ty = p.nat_ty();
    // `IdType A = A`, so `IdType Nat` is a type argument that isn't quick.
    let id_type =
        define(&mut p.g, "IdType", arrow(ty(), ty()), lam("A", v(0))).expect("IdType checks");
    let keep = define(
        &mut p.g,
        "keep",
        pi("A", ty(), pi("n", nat_ty.clone(), nat_ty.clone())),
        lam("A", lam("n", v(0))),
    )
    .expect("keep checks");
    let erasure = stitchwort_core::erase::of_def(&p.g.ev(), keep).expect("keep is final");
    assert_eq!(&*erasure.params, &[true, false]);

    let non_quick_type = app(Term::Def(id_type), [nat_ty]);
    let term = app(Term::Def(keep), [non_quick_type, p.num(1)]);
    let plain = eval(&p.g.ev(), &[], &term).unwrap();
    let plain = quote(&p.g.ev(), 0, &plain).unwrap();
    assert_eq!(nat_value(&plain), Some(1));

    let _running = p.g.machine.erasure.running();
    let ran = eval(&p.g.ev(), &[], &term).unwrap();
    let ran = quote(&p.g.ev(), 0, &ran).unwrap();
    assert_eq!(nat_value(&ran), Some(1));
}
