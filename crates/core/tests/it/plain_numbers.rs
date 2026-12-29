//! The plain reference evaluator writes a number out as `Succ`s, so it has a
//! largest one (SW-3834).

use std::rc::Rc;

use crate::common::*;
use stitchwort_core::budget::ResourceError;
use stitchwort_core::term::Term;
use stitchwort_core::{native, reference};

/// Plain mode with a largest number of its own, for as long as this lives.
struct Plain;

impl Plain {
    fn up_to(limit: u64) -> Plain {
        reference::set_plain(true);
        reference::set_plain_number_limit(Some(limit));
        Plain
    }
}

impl Drop for Plain {
    fn drop(&mut self) {
        reference::set_plain(false);
        reference::set_plain_number_limit(None);
    }
}

/// A number past the limit gives the resource error, before any of it is
/// built: `2^1074` answers at once. One within it computes.
#[test]
fn a_number_too_large_to_write_out_is_a_resource_error() {
    let mut p = Prelude::new();
    native::register_nat(&mut p.g, p.nat).expect("Nat");
    let ev = p.g.ev();
    let number = |n: num_bigint::BigUint| Term::Nat(Rc::new(n));
    let _plain = Plain::up_to(100);

    let written = reference::eval(&ev, &[], &number(100u32.into())).expect("100 fits");
    let by_hand = reference::eval(&ev, &[], &p.num(100)).expect("evaluates");
    assert!(reference::conv(&ev, 0, &written, &by_hand).expect("compares"));

    for large in [101u32.into(), num_bigint::BigUint::from(1u32) << 1074] {
        assert_eq!(
            reference::eval(&ev, &[], &number(large)).err(),
            Some(ResourceError::Size(100))
        );
    }
}
