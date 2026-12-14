//! Applying something that isn't a function, and taking a field of
//! something that isn't a record (SW-6959), as `j_non_proof.rs` does for a
//! `J` on a non-proof. Only an ill-typed term does either, which the kernel
//! never evaluates; but the elaborator evaluates terms before the kernel
//! checks them. Neither has a value to be stuck as, so evaluation ends with
//! [`ResourceError::IllTyped`] in both evaluators, and a running program
//! still panics.

use crate::common::*;
use std::cell::RefCell;
use std::rc::Rc;
use stitchwort_core::ev::{Ev, Metas};
use stitchwort_core::value::{eval, force};
use stitchwort_core::{DataId, ResourceError, Sort, Term, Value, check, reference};

/// `type Pos = MkPos (row: Nat) (column: Nat)`, a record with eta, under
/// the name `name`.
fn position(p: &mut Prelude, name: &str) -> DataId {
    let nat = p.nat_ty();
    let pos = check::declare_data_group_as(
        &mut p.g,
        vec![],
        Sort::Type(0),
        vec![(name.into(), name.into(), span(), true)],
    )
    .expect("parameters check")[0];
    check::define_ctors(
        &mut p.g,
        pos,
        vec![ctor("MkPos", vec![("row", nat.clone()), ("column", nat)])],
    )
    .expect("Pos");
    pos
}

/// `v0 1`.
fn call(p: &Prelude) -> Term {
    app(v(0), [p.num(1)])
}

/// `v0.row`.
fn row(pos: DataId) -> Term {
    Term::Proj(pos, 0, Rc::new(v(0)))
}

/// `[7]`, the environment the terms above run in.
fn seven(p: &Prelude) -> Vec<Value> {
    vec![eval(&p.g.ev(), &[], &p.num(7)).unwrap()]
}

#[test]
fn applying_a_number_is_an_ill_typed_error_in_both_evaluators() {
    let p = Prelude::new();
    let g = p.g.ev();
    let env = seven(&p);
    assert_eq!(
        eval(&g, &env, &call(&p)).err(),
        Some(ResourceError::IllTyped)
    );
    assert_eq!(
        reference::eval(&g, &env, &call(&p)).err(),
        Some(ResourceError::IllTyped)
    );
}

#[test]
fn a_field_of_a_number_is_an_ill_typed_error_in_both_evaluators() {
    let mut p = Prelude::new();
    let pos = position(&mut p, "Pos");
    let g = p.g.ev();
    let env = seven(&p);
    assert_eq!(
        eval(&g, &env, &row(pos)).err(),
        Some(ResourceError::IllTyped)
    );
    assert_eq!(
        reference::eval(&g, &env, &row(pos)).err(),
        Some(ResourceError::IllTyped)
    );
}

/// A field of another record's constructor: the kernel's typing refuses
/// it (the Lean projection bug, docs/proposals/records.md §7.6), and it is
/// never taken apart.
#[test]
fn a_field_of_another_records_constructor_is_ill_typed() {
    let mut p = Prelude::new();
    let pos = position(&mut p, "Pos");
    let other = position(&mut p, "Other");
    let g = p.g.ev();
    let built = Term::ctor(other, 0, vec![p.num(3), p.num(4)]);
    let term = Term::Proj(pos, 0, Rc::new(built));
    assert_eq!(eval(&g, &[], &term).err(), Some(ResourceError::IllTyped));
    assert_eq!(
        reference::eval(&g, &[], &term).err(),
        Some(ResourceError::IllTyped)
    );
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

/// The spine paths: `?0 1` and `?0.row` stuck, then `?0` solved with a
/// number. Forcing replays the spine on the solution (the machine's
/// `Replay` and `ReplayElim`, the reference's `apply_spine`).
#[test]
fn eliminations_stuck_on_an_unknown_solved_with_a_number_are_ill_typed() {
    let mut p = Prelude::new();
    let pos = position(&mut p, "Pos");
    let metas = One(RefCell::new(None));
    let g = Ev {
        metas: &metas,
        ..p.g.ev()
    };
    let terms = [
        app(Term::Meta(0), [p.num(1)]),
        Term::Proj(pos, 0, Rc::new(Term::Meta(0))),
    ];
    let stuck: Vec<(Value, Value)> = terms
        .iter()
        .map(|t| {
            let machine = eval(&g, &[], t).unwrap();
            let refr = reference::eval(&g, &[], t).unwrap();
            assert!(matches!(machine, Value::Neutral(..)), "{machine:?}");
            assert!(matches!(refr, Value::Neutral(..)), "{refr:?}");
            (machine, refr)
        })
        .collect();
    *metas.0.borrow_mut() = Some(eval(&g, &[], &p.num(7)).unwrap());
    for (machine, refr) in stuck {
        assert_eq!(force(&g, machine).err(), Some(ResourceError::IllTyped));
        assert_eq!(
            reference::force(&g, refr).err(),
            Some(ResourceError::IllTyped)
        );
    }
}

/// A running program applying a number is a compiler bug: it fails loudly.
#[test]
#[should_panic(expected = "internal error: applying")]
fn a_running_program_applying_a_number_panics() {
    let p = Prelude::new();
    let g = p.g.ev();
    let env = seven(&p);
    let _running = g.machine.erasure.running();
    let _ = eval(&g, &env, &call(&p));
}

/// The reference's twin of the test above.
#[test]
#[should_panic(expected = "internal error: applying a non-function")]
fn a_running_program_applying_a_number_panics_in_the_reference() {
    let p = Prelude::new();
    let g = p.g.ev();
    let env = seven(&p);
    let _running = g.machine.erasure.running();
    let _ = reference::eval(&g, &env, &call(&p));
}

/// A running program taking a field of a number fails loudly too.
#[test]
#[should_panic(expected = "internal error: projecting field 0 of")]
fn a_running_program_taking_a_field_of_a_number_panics() {
    let mut p = Prelude::new();
    let pos = position(&mut p, "Pos");
    let g = p.g.ev();
    let env = seven(&p);
    let _running = g.machine.erasure.running();
    let _ = eval(&g, &env, &row(pos));
}

/// The reference's twin of the test above.
#[test]
#[should_panic(expected = "internal error: a projection of a non-record")]
fn a_running_program_taking_a_field_of_a_number_panics_in_the_reference() {
    let mut p = Prelude::new();
    let pos = position(&mut p, "Pos");
    let g = p.g.ev();
    let env = seven(&p);
    let _running = g.machine.erasure.running();
    let _ = reference::eval(&g, &env, &row(pos));
}
