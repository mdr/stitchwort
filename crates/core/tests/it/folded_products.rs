//! `k * x` for a number `k` and a stuck `x` stays the call while checking
//! (`native::folds_mul`, SW-321, SW-9455), and equals all that it equalled
//! when it was computed to a sum of `k` parts. With the natives off it still
//! is, which is what these compare with.
//!
//! `+`'s rules R3 and R4 are off here (they are bound to the library's
//! `Nat.add` only): `crates/driver/tests/proofs/nat_add_rule.rs` has the
//! products that need them.

use std::cell::RefCell;
use std::rc::Rc;

use crate::common::*;
use num_bigint::BigUint;
use stitchwort_core::native::{Native, register_nat, register_native_unpinned};
use stitchwort_core::value::{Head, Value, conv, eval, is_folded};
use stitchwort_core::{DefId, Ev, Term, reference};

struct Products {
    p: Prelude,
    mul: DefId,
    /// `half (Succ (Succ n)) = Succ (half n)`, and 0 otherwise: a call that
    /// is stuck on a variable.
    half: DefId,
}

fn products() -> Products {
    let mut p = Prelude::new();
    register_nat(&mut p.g, p.nat).expect("Nat");
    register_native_unpinned(&mut p.g, p.add, Native::Add).expect("add");
    let (nat, nat_ty) = (p.nat, p.nat_ty());
    let mul = declare(
        &mut p.g,
        "mul",
        arrow(nat_ty.clone(), arrow(nat_ty.clone(), nat_ty.clone())),
    );
    // m, n, and m' in the second branch.
    let again = p.plus(v(1), app(Term::Def(mul), [v(0), v(1)]));
    let branches = vec![(vec![], Term::Ctor(nat, 0, vec![])), (vec!["m'"], again)];
    let body = lam("m", lam("n", case(1, nat, branches)));
    stitchwort_core::check::define_def(&mut p.g, mul, &body).expect("mul");
    register_native_unpinned(&mut p.g, mul, Native::Mul).expect("mul");
    let half = declare(&mut p.g, "half", arrow(nat_ty.clone(), nat_ty));
    let zero = || Term::Ctor(nat, 0, vec![]);
    let inner = Term::ctor(nat, 1, vec![app(Term::Def(half), [v(0)])]);
    let inner = case(0, nat, vec![(vec![], zero()), (vec!["b"], inner)]);
    let body = lam(
        "n",
        case(0, nat, vec![(vec![], zero()), (vec!["a"], inner)]),
    );
    stitchwort_core::check::define_def(&mut p.g, half, &body).expect("half");
    Products { p, mul, half }
}

fn num(k: impl Into<BigUint>) -> Term {
    Term::Nat(Rc::new(k.into()))
}

impl Products {
    fn times(&self, k: impl Into<BigUint>, x: Term) -> Term {
        app(Term::Def(self.mul), [num(k), x])
    }

    /// `x + (x + … + 0)`, `k` times.
    fn sum(&self, k: usize, x: &Term) -> Term {
        (0..k).fold(num(0u32), |sum, _| self.p.plus(x.clone(), sum))
    }
}

/// `a` and `b` are convertible, or not, as `expected` says: each way round,
/// by the machine and by the reference.
fn compare(ev: &Ev, level: usize, a: &Value, b: &Value, expected: bool, what: &str) {
    for (a, b) in [(a, b), (b, a)] {
        assert_eq!(conv(ev, level, a, b), Ok(expected), "{what}");
        assert_eq!(reference::conv(ev, level, a, b), Ok(expected), "{what}");
    }
}

fn unknown(m: usize) -> Value {
    Value::Neutral(Head::Meta(m), Vec::new().into())
}

/// The unknowns solved so far, `?0` first.
struct Solutions(RefCell<Vec<Value>>);

impl stitchwort_core::Metas for Solutions {
    fn solution(&self, m: usize) -> Option<Value> {
        self.0.borrow().get(m).cloned()
    }
    fn epoch(&self) -> u64 {
        1
    }
    fn solved(&self) -> u64 {
        self.0.borrow().len() as u64
    }
}

/// Every form of `k * x`, for some `k` and stuck `x`, equals every other of
/// the same product and none of another one, whichever evaluator and mode it
/// was made in. Taking all the pairs also says that conversion is transitive
/// on them.
#[test]
fn a_product_equals_each_form_of_it_and_no_other_product() {
    let mut d = products();
    let half = |n: Term| app(Term::Def(d.half), [n]);
    // Two variables; `half x`; a sum with a call in it; products in products.
    let factors = [
        v(1),
        v(0),
        half(v(1)),
        d.p.plus(v(1), half(v(0))),
        d.times(3u32, v(1)),
        d.times(2u32, half(v(0))),
        app(Term::Def(d.mul), [v(1), v(0)]),
    ];
    let mut forms: Vec<((usize, usize), Value)> = Vec::new();
    for (i, x) in factors.iter().enumerate() {
        for k in 1..4usize {
            let terms = [
                d.times(k, x.clone()),
                d.p.plus(x.clone(), d.times(k - 1, x.clone())),
                d.sum(k, x),
            ];
            for natives in [true, false] {
                d.p.g.env.set_disable_natives(!natives);
                for glue in [true, false] {
                    d.p.g.machine.glue.set(glue);
                    for term in &terms {
                        let env = [Value::var(0), Value::var(1)];
                        let g = &d.p.g.ev();
                        forms.push(((i, k), eval(g, &env, term).unwrap()));
                        if !glue {
                            forms.push(((i, k), reference::eval(g, &env, term).unwrap()));
                        }
                    }
                }
            }
            d.p.g.env.set_disable_natives(false);
            d.p.g.machine.glue.set(false);
        }
    }
    let g = &d.p.g.ev();
    for (a, x) in &forms {
        for (b, y) in &forms {
            assert_eq!(conv(g, 2, x, y), Ok(a == b), "{a:?} {b:?}: {x:?}, {y:?}");
            let same = reference::conv(g, 2, x, y);
            assert_eq!(same, Ok(a == b), "reference, {a:?} {b:?}: {x:?}, {y:?}");
        }
    }
}

/// The call stays for a large number, and is compared with itself, with one
/// step of it and with numbers without counting the number down.
#[test]
fn a_large_multiple_of_a_stuck_call_stays_the_call() {
    let d = products();
    let g = &d.p.g.ev();
    let big: BigUint = BigUint::from(1u32) << 64;
    let env = [Value::var(0)];
    let value = |t: &Term| eval(g, &env, t).unwrap();
    for x in [v(0), app(Term::Def(d.half), [v(0)])] {
        let product = value(&d.times(big.clone(), x.clone()));
        assert!(is_folded(g, &product), "{product:?}");
        let less = d.times(big.clone() - 1u32, x.clone());
        let step = value(&d.p.plus(x.clone(), less));
        compare(g, 1, &product, &product, true, "itself");
        compare(g, 1, &product, &step, true, "one step");
        for n in [BigUint::from(0u32), BigUint::from(5u32), big.clone()] {
            compare(g, 1, &product, &value(&num(n)), false, "a number");
        }
        let more = value(&d.p.succ(x.clone()));
        compare(g, 1, &product, &more, false, "a successor");
    }
}

/// `0 * x` is 0, and `1 * x` for a stuck call one step, `x + 0`.
#[test]
fn no_times_and_once() {
    let d = products();
    let g = &d.p.g.ev();
    let value = |t: &Term| eval(g, &[Value::var(0)], t).unwrap();
    let half = app(Term::Def(d.half), [v(0)]);
    for x in [v(0), half.clone()] {
        let none = value(&d.times(0u32, x));
        assert!(matches!(&none, Value::Nat(n) if **n == BigUint::from(0u32)));
    }
    let once = value(&d.times(1u32, half.clone()));
    assert!(!is_folded(g, &once), "{once:?}");
    compare(g, 1, &once, &value(&d.sum(1, &half)), true, "1 * x");
}

/// A product made while its second factor was an unknown is what the product
/// of the solution is, once there is one: a number, a successor, a variable
/// or a stuck call; and so is what a `case` makes of it then.
#[test]
fn a_product_of_an_unknown_follows_its_solution() {
    let d = products();
    let half = app(Term::Def(d.half), [v(0)]);
    let solutions = [num(0u32), num(4u32), d.p.succ(v(0)), v(0), half.clone()];
    for k in [1u32, 2, 3] {
        for solution in &solutions {
            let metas = Solutions(RefCell::new(Vec::new()));
            let ev = Ev {
                metas: &metas,
                ..d.p.g.ev()
            };
            let product = d.times(k, v(0));
            let before = eval(&ev, &[unknown(0)], &product).unwrap();
            assert_eq!(is_folded(&ev, &before), k > 1, "{before:?}");
            compare(&ev, 1, &before, &before, true, "unsolved");
            let other = eval(&ev, &[unknown(1)], &product).unwrap();
            compare(&ev, 1, &before, &other, false, "another unknown");
            let solved = eval(&ev, &[Value::var(0)], solution).unwrap();
            metas.0.borrow_mut().push(solved.clone());
            let after = eval(&ev, std::slice::from_ref(&solved), &product).unwrap();
            let what = format!("{k} * ?0, ?0 := {solution:?}");
            if k > 1 {
                compare(&ev, 1, &before, &after, true, &what);
            }
            // `half` reads the product, made before or after.
            let case = app(Term::Def(d.half), [v(0)]);
            let read = |made: &Value| eval(&ev, std::slice::from_ref(made), &case);
            if k > 1 {
                let (x, y) = (read(&before).unwrap(), read(&after).unwrap());
                compare(&ev, 1, &x, &y, true, &what);
            }
        }
    }
}
