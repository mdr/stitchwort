//! `k * x` for a number `k` and a stuck `x` stays the call while checking
//! (`native::folds_mul`, SW-321, SW-9455), and equals all that it equalled
//! when it was computed to a sum of `k` parts. With the natives off it still
//! is, which is what these compare with.
//!
//! `+`'s rules R3 and R4, which only the library's `Nat.add` has, are bound
//! to the `add` of these tests too, except where a test says so:
//! `crates/driver/tests/proofs/nat_add_rule.rs` has more products with the
//! library's own.

use std::cell::RefCell;
use std::rc::Rc;

use crate::common::*;
use num_bigint::BigUint;
use stitchwort_core::native::{
    Native, bind_add_rules_unpinned, register_nat, register_native_unpinned,
};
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
    let mut d = products_without_rules();
    bind_add_rules_unpinned(&mut d.p.g, d.p.add);
    d
}

fn products_without_rules() -> Products {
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
/// on them. With `+`'s rules and without.
#[test]
fn a_product_equals_each_form_of_it_and_no_other_product() {
    forms_are_equal(products(), true);
    forms_are_equal(products_without_rules(), false);
}

fn forms_are_equal(mut d: Products, rules: bool) {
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
            // By R3, `1 * (3 * x)` is `3 * x`, and `1 * (2 * half y)` is
            // `2 * half y`, which is a factor of none here.
            let (i, k) = if rules && (i, k) == (4, 1) {
                (0, 3)
            } else {
                (i, k)
            };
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

/// `k * (k * (… x))`, `depth` products.
fn nest(d: &Products, k: &BigUint, depth: usize, x: &Term) -> Term {
    (0..depth).fold(x.clone(), |x, _| d.times(k.clone(), x))
}

/// The steps that `f` takes.
fn steps<T>(g: &Ev, f: impl FnOnce() -> T) -> (T, u64) {
    let before = g.machine.budget.total_work();
    let out = f();
    (out, g.machine.budget.total_work() - before)
}

/// What a stuck `x` can be: a variable, a product of two, a call.
fn stuck(d: &Products) -> [Term; 3] {
    [
        v(1),
        app(Term::Def(d.mul), [v(1), v(0)]),
        app(Term::Def(d.half), [v(1)]),
    ]
}

/// Products in products: a nest, and a `case` on it (`half`), are the same
/// with each evaluator and with the natives on and off, and no other nest's.
#[test]
fn a_nest_of_products_is_the_same_in_every_mode() {
    let mut d = products();
    let env = [Value::var(0), Value::var(1)];
    let mut made: Vec<((usize, u32, usize, bool), Value)> = Vec::new();
    for (i, x) in stuck(&d).iter().enumerate() {
        for k in [2u32, 3] {
            for depth in 1..4usize {
                let product = nest(&d, &k.into(), depth, x);
                let case = app(Term::Def(d.half), [product.clone()]);
                for (read, term) in [(false, &product), (true, &case)] {
                    for natives in [true, false] {
                        d.p.g.env.set_disable_natives(!natives);
                        let g = &d.p.g.ev();
                        let fast = eval(g, &env, term).unwrap();
                        let slow = reference::eval(g, &env, term).unwrap();
                        made.push(((i, k, depth, read), fast));
                        made.push(((i, k, depth, read), slow));
                    }
                    d.p.g.env.set_disable_natives(false);
                }
            }
        }
    }
    let g = &d.p.g.ev();
    for (a, x) in &made {
        for (b, y) in &made {
            compare(g, 2, x, y, a == b, &format!("{a:?} and {b:?}"));
        }
    }
}

/// A `case` on a nest, a native that reads it, and two copies compared, equal
/// and not, take steps that grow with its depth, not by a factor a level
/// (SW-9455's review, F1: 4.5 times a level for `k = 2`).
#[test]
fn a_nest_of_products_is_read_in_steps_that_grow_with_its_depth() {
    let d = products();
    let g = &d.p.g.ev();
    let env = [Value::var(0), Value::var(1)];
    let value = |t: &Term| eval(g, &env, t).unwrap();
    let big = BigUint::from(1u32) << 64;
    for k in [2u32.into(), 3u32.into(), 5u32.into(), big] {
        for (i, x) in stuck(&d).iter().enumerate() {
            let made = |depth: usize| nest(&d, &k, depth, x);
            let case = |depth| {
                let term = app(Term::Def(d.half), [made(depth)]);
                steps(g, || value(&term)).1
            };
            let native = |depth| {
                let term = app(Term::Def(d.mul), [d.p.succ(v(0)), made(depth)]);
                steps(g, || value(&term)).1
            };
            let compared = |a: Term, b: Term, equal: bool| {
                let (a, b) = (value(&a), value(&b));
                let (same, steps) = steps(g, || conv(g, 2, &a, &b));
                assert_eq!(same, Ok(equal));
                steps
            };
            let copies = |depth| compared(made(depth), made(depth), true);
            let different = |depth| compared(made(depth), nest(&d, &k, depth, &v(0)), false);
            let counts: [(&str, &dyn Fn(usize) -> u64); 4] = [
                ("case", &case),
                ("native", &native),
                ("copies", &copies),
                ("different", &different),
            ];
            for (what, count) in counts {
                let [a, b, c] = [16, 32, 64].map(count);
                println!("{what}, k = {k}, x {i}: {a} {b} {c}");
                // Twice the levels more, about twice the steps more.
                assert!(
                    c - b <= 3 * (b - a) + 64 && c < 10_000,
                    "{what}, k = {k}, x {i}: {a}, {b}, {c} steps at depth 16, 32, 64"
                );
            }
        }
    }
}

/// `0 * x` is 0, and `1 * x` for a stuck call is the call.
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
    compare(g, 1, &once, &value(&half), true, "1 * x is x");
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
            compare(&ev, 1, &before, &after, true, &what);
            // `half` reads the product, made before or after.
            let case = app(Term::Def(d.half), [v(0)]);
            let read = |made: &Value| eval(&ev, std::slice::from_ref(made), &case);
            let (x, y) = (read(&before).unwrap(), read(&after).unwrap());
            compare(&ev, 1, &x, &y, true, &what);
        }
    }
}
