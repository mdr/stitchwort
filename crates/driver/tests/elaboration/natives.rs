//! Native implementations against the definitions they replace
//! (`stitchwort_core::native`). The natives are trusted, so these tests are
//! what stands between a bug in one and the kernel accepting `2 + 2 = 5`.

use stitchwort_core::check::{declare_def, define_def};
use stitchwort_core::native::{self, Native};
use stitchwort_core::reference;
use stitchwort_core::value::{apply, conv, eval, force, quote, quote_folded};
use stitchwort_core::{BigUint, DefId, Kernel, Term, Value};
use stitchwort_driver::driver::Session;
use stitchwort_elab::{Elaborator, prelude};
use stitchwort_syntax::{SourceMap, parse_module};

fn def(g: &stitchwort_core::Ev, name: &str) -> DefId {
    DefId(
        g.env
            .defs()
            .iter()
            .position(|d| &**d.name() == name)
            .unwrap_or_else(|| panic!("no `{name}` in the prelude")),
    )
}

fn nat(n: u64) -> Value {
    native::nat_value(BigUint::from(n))
}

fn call(g: &stitchwort_core::Ev, id: DefId, args: &[Value]) -> Value {
    let mut f = eval(g, &[], &Term::Def(id)).unwrap();
    for arg in args {
        f = apply(g, f, arg.clone()).unwrap();
    }
    force(g, f).unwrap()
}

/// Runs `op` with natives on, and its definition with every native off, on
/// numbers `args`, and checks the whole results are the same.
fn compare(g: &mut Kernel, op: Native, args: &[Value]) {
    let id = def(&g.ev(), op.name());
    assert_eq!(
        g.env.builtins().native(id),
        Some(op),
        "`{}` isn't native",
        op.name()
    );
    let fast = call(&g.ev(), id, args);
    g.env.set_disable_natives(true);
    let slow = call(&g.ev(), id, args);
    g.env.set_disable_natives(false);
    same_result(&g.ev(), &format!("{}{args:?}", op.name()), &fast, &slow);
}

/// Checks that a native's whole result is definitionally the definition's,
/// not just the same answer. One variable is in scope.
fn same_result(g: &stitchwort_core::Ev, what: &str, fast: &Value, slow: &Value) {
    let shown = |v: &Value| match quote(g, 1, v) {
        Ok(term) => format!("{term:?}"),
        Err(e) => format!("{v:?} ({e:?})"),
    };
    assert!(
        conv(g, 1, fast, slow).unwrap(),
        "{what}: native {}, definition {}",
        shown(fast),
        shown(slow)
    );
}

#[test]
fn natives_agree_with_their_definitions_on_small_numbers() {
    let mut session = Session::new();
    let g = &mut session.elab.kernel;
    for op in Native::ALL {
        match op.arity() {
            2 => {
                for m in 0..=24 {
                    for n in 0..=24 {
                        compare(g, op, &[nat(m), nat(n)]);
                    }
                }
            }
            3 => {
                for a in 0..=12 {
                    for b in 0..=12 {
                        for c in 0..=12 {
                            compare(g, op, &[nat(a), nat(b), nat(c)]);
                        }
                    }
                }
            }
            n => panic!("no inputs for arity {n}"),
        }
    }
}

/// Runs `f` with room for the definitions' unary recursion.
fn with_big_stack(f: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(f)
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn natives_agree_with_their_definitions_on_random_numbers() {
    with_big_stack(random_numbers);
}

fn random_numbers() {
    let mut session = Session::new();
    let g = &mut session.elab.kernel;
    // A small linear congruential generator, so failures are reproducible.
    let mut state: u64 = 0x5717_c4b0_e7a1_1234;
    let mut next = |bound: u64| {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        (state >> 33) % bound
    };
    // The definitions count in unary, so inputs stay small enough for the stack.
    for _ in 0..300 {
        for op in Native::ALL {
            let bound = if op == Native::Mul { 30 } else { 100 };
            let args: Vec<Value> = (0..op.arity()).map(|_| nat(next(bound))).collect();
            compare(g, op, &args);
        }
    }
}

#[test]
fn natives_accept_succ_around_a_number() {
    let session = Session::new();
    let g = &session.elab.ev();
    let nat_data = g.env.builtins().nat.unwrap();
    // `Succ 4`, built without the evaluator's compaction.
    let succ_4 = Value::Ctor(nat_data, 1, vec![nat(4)].into());
    let zero = Value::Ctor(nat_data, 0, Vec::new().into());
    assert_eq!(
        native::as_nat(g, &call(g, def(g, "Nat.add"), &[succ_4, zero])).unwrap(),
        Some(BigUint::from(5u32))
    );
}

#[test]
fn natives_wait_for_numbers() {
    let session = Session::new();
    let g = &session.elab.ev();
    // `add x y` with both unknown stays as it is, as the definition would.
    let stuck = call(g, def(g, "Nat.add"), &[Value::var(0), Value::var(1)]);
    assert!(matches!(stuck, Value::Neutral(..)), "{stuck:?}");
    // `add x 3` computes on its second argument (R4, `nat_add.rs`), with the
    // natives on or off: `3 + x`.
    let moved = call(g, def(g, "Nat.add"), &[Value::var(0), nat(3)]);
    assert!(matches!(moved, Value::NatAdd(..)), "{moved:?}");
    // `sub x 3` stays as it is.
    let stuck = call(g, def(g, "Nat.sub"), &[Value::var(0), nat(3)]);
    assert!(matches!(stuck, Value::Neutral(..)), "{stuck:?}");
}

#[test]
fn big_numbers_compute_without_counting() {
    let session = Session::new();
    let g = &session.elab.ev();
    let big = |s: &str| native::nat_value(s.parse::<BigUint>().unwrap());
    let product = call(
        g,
        def(g, "Nat.mul"),
        &[
            big("123456789012345678901234567890"),
            big("987654321098765432109876543210"),
        ],
    );
    assert!(
        conv(
            g,
            0,
            &product,
            &big("121932631137021795226185032733622923332237463801111263526900")
        )
        .unwrap()
    );
    // Matching on a big number takes the `Succ` branch: `pred` subtracts one.
    let pred = call(g, def(g, "Nat.pred"), &[big("1000000000000000000000")]);
    assert!(conv(g, 0, &pred, &big("999999999999999999999")).unwrap());
}

#[test]
fn a_number_is_its_succ_chain() {
    let session = Session::new();
    let g = &session.elab.ev();
    let d = g.env.builtins().nat.unwrap();
    let three = Value::Ctor(
        d,
        1,
        vec![Value::Ctor(
            d,
            1,
            vec![Value::Ctor(
                d,
                1,
                vec![Value::Ctor(d, 0, vec![].into())].into(),
            )]
            .into(),
        )]
        .into(),
    );
    assert!(conv(g, 0, &nat(3), &three).unwrap());
    assert!(conv(g, 0, &three, &nat(3)).unwrap());
    assert!(!conv(g, 0, &nat(2), &three).unwrap());
    assert!(!conv(g, 0, &nat(4), &three).unwrap());
    assert!(!conv(g, 0, &nat(0), &Value::Ctor(d, 1, vec![nat(0)].into())).unwrap());
    // `Succ x` is not any particular number.
    assert!(
        !conv(
            g,
            0,
            &nat(1),
            &Value::Ctor(d, 1, vec![Value::var(0)].into())
        )
        .unwrap()
    );
}

/// Elaborates `source` as if it were the prelude, returning the error codes.
fn as_prelude(source: &str) -> Vec<&'static str> {
    let mut sources = SourceMap::new();
    let file = sources.add("<prelude>", source);
    let module = parse_module(file, source).expect("parses");
    let mut elab = Elaborator::new();
    elab.set_loading_prelude(true);
    let mut diagnostics = elab.elaborate_module(&module);
    // The elaborator only proposes `L-FORALL-ARROW`; the text decides.
    stitchwort_elab::keep_written_arrows(&mut diagnostics, |_| Some(source));
    // A doc's link to a library file outside the prelude names nothing yet:
    // the driver keeps these until the whole library is there.
    diagnostics
        .into_iter()
        .map(|d| d.code)
        .filter(|code| *code != "W-DOC-LINK")
        .collect()
}

#[test]
fn the_real_prelude_registers_every_native() {
    assert_eq!(as_prelude(prelude()), Vec::<&str>::new());
    let session = Session::new();
    let g = &session.elab.ev();
    for op in Native::ALL {
        assert_eq!(g.env.builtins().native(def(g, op.name())), Some(op));
    }
}

/// A native is bound to one definition, once: a second registration, even
/// of the pinned definition itself, is refused, so which definition a
/// native computes never depends on the order things were registered in.
#[test]
fn a_native_is_registered_once() {
    let mut session = Session::new();
    let g = &mut session.elab.kernel;
    let add = def(&g.ev(), Native::Add.name());
    let again = native::register_native(g, add, Native::Add).unwrap_err();
    assert_eq!(again.code, "E-BUILTIN");
    assert!(again.message.contains("already"), "{}", again.message);
    // Another definition is refused for its pin before anything else.
    let sub = def(&g.ev(), Native::Sub.name());
    let other = native::register_native(g, sub, Native::Add).unwrap_err();
    assert!(other.message.contains("`Nat.add`"), "{}", other.message);
    assert_eq!(g.env.builtins().native(add), Some(Native::Add));
}

#[test]
fn builtins_with_the_wrong_shape_are_refused() {
    // An extra constructor would make native matching wrong.
    assert_eq!(
        as_prelude("type Nat : Type =\n  | Zero\n  | Succ (n : Nat)\n  | Extra\n"),
        ["E-BUILTIN"]
    );
    // Constructors in the other order.
    assert_eq!(
        as_prelude("type Nat : Type =\n  | Succ (n : Nat)\n  | Zero\n"),
        ["E-BUILTIN"]
    );
    let nat = "type Nat : Type =\n  | Zero\n  | Succ (n : Nat)\n";
    // `add` with the wrong type.
    assert_eq!(
        as_prelude(&format!("{nat}\ndef Nat.add (n : Nat) : Nat := n\n")),
        ["E-BUILTIN"]
    );
    // `Bool` with a field.
    assert_eq!(
        as_prelude(&format!(
            "{nat}\ntype Bool : Type =\n  | False\n  | True (n : Nat)\n"
        )),
        ["E-BUILTIN"]
    );
    // `leq` before `Bool` is registered.
    assert_eq!(
        as_prelude(&format!(
            "{nat}\ntype B : Type =\n  | F\n  | T\n\ndef Nat.leq (m : Nat) (n : Nat) : B := T\n"
        )),
        ["E-BUILTIN"]
    );
    // Outside the prelude, these names mean nothing special.
    let mut session = Session::new();
    assert!(
        session
            .load("user.sw", "def eqNat2 (m : Nat) (n : Nat) : Nat := m\n")
            .is_ok()
    );
}

/// `k + x` for an unknown `x` (variable `level`), or the number `k`.
fn plus_var(k: u64, level: Option<usize>) -> Value {
    native::from_view(BigUint::from(k), level.map(Value::var))
}

/// `base` under `k` `Succ` constructors (not the compact `k + base`).
fn succs(g: &stitchwort_core::Ev, k: u64, base: Value) -> Value {
    let nat = g.env.builtins().nat.expect("`Nat` is bound");
    (0..k).fold(base, |v, _| Value::Ctor(nat, 1, vec![v].into()))
}

#[test]
fn shortcuts_with_unknowns_agree_with_the_definitions() {
    with_big_stack(|| {
        let mut session = Session::new();
        let g = &mut session.elab.kernel;
        for op in [
            Native::Add,
            Native::Sub,
            Native::Leq,
            Native::EqNat,
            Native::Mul,
        ] {
            let id = def(&g.ev(), op.name());
            for k1 in 0..12 {
                for k2 in 0..12 {
                    // `k1 + x` against `k2 + y`, `k2`, and `k2 + x`; and
                    // against `y` under `k2` `Succ` constructors; and `x`
                    // under `k1` `Succ` constructors against `k2`. For `Add`
                    // these are sums stuck on either side, or both, which
                    // compute on the second side when stuck on the first
                    // (R3 and R4, `nat_add.rs`; crates/driver/tests/
                    // nat_add_rule.rs has the reference evaluator too).
                    for (a, b) in [
                        (plus_var(k1, Some(0)), plus_var(k2, Some(1))),
                        (plus_var(k1, Some(0)), plus_var(k2, None)),
                        (plus_var(k1, None), plus_var(k2, Some(0))),
                        (plus_var(k1, Some(0)), plus_var(k2, Some(0))),
                        (plus_var(k1, Some(0)), succs(&g.ev(), k2, Value::var(1))),
                        (succs(&g.ev(), k1, Value::var(0)), plus_var(k2, None)),
                    ] {
                        let fast = call(&g.ev(), id, &[a.clone(), b.clone()]);
                        g.env.set_disable_natives(true);
                        let slow = call(&g.ev(), id, &[a.clone(), b.clone()]);
                        g.env.set_disable_natives(false);
                        assert!(
                            conv(&g.ev(), 2, &fast, &slow).unwrap(),
                            "{}({a:?}, {b:?}): native {fast:?}, definition {slow:?}",
                            op.name()
                        );
                    }
                }
            }
        }
        // `divFuel`'s shortcut, natives on against off, over every way it
        // can stop (fuel used up, too few known `Succ`s left, `d` 0 or 1).
        let id = def(&g.ev(), Native::DivFuel.name());
        for kf in 0..7 {
            for k in 0..10 {
                for d in 0..5 {
                    for [fuel, n] in division_cases(&g.ev(), kf, k) {
                        let args = [fuel, n, nat(d)];
                        let fast = call(&g.ev(), id, &args);
                        g.env.set_disable_natives(true);
                        let slow = call(&g.ev(), id, &args);
                        g.env.set_disable_natives(false);
                        assert!(
                            conv(&g.ev(), 2, &fast, &slow).unwrap(),
                            "Nat.divFuel({args:?}): native {fast:?}, definition {slow:?}"
                        );
                    }
                }
            }
        }
    });
}

/// Fuel and numerator for `Nat.divFuel` with `kf` and `k` known `Succ`s, over
/// unknowns 0 and 1: both open, either closed, the same unknown, and as
/// `Succ` constructors rather than the compact `k + x`.
fn division_cases(g: &stitchwort_core::Ev, kf: u64, k: u64) -> [[Value; 2]; 6] {
    [
        [plus_var(kf, Some(0)), plus_var(k, Some(1))],
        [plus_var(kf, Some(0)), plus_var(k, None)],
        [plus_var(kf, None), plus_var(k, Some(0))],
        [plus_var(kf, Some(0)), plus_var(k, Some(0))],
        [succs(g, kf, Value::var(0)), succs(g, k, Value::var(1))],
        [succs(g, kf, Value::var(0)), plus_var(k, Some(0))],
    ]
}

/// `divFuel`'s shortcut hands the evaluator a count of `Succ`s to add to the
/// rest (`Outcome::Succs`), which the machine and the reference evaluator
/// each do their own way: their normal forms agree, natives on and off. And
/// `(x + 2^128) / 2`, 2^127 steps of the definition, takes a few.
#[test]
fn the_division_shortcut_is_the_same_in_both_evaluators() {
    with_big_stack(|| {
        let mut session = Session::new();
        let g = &mut session.elab.kernel;
        let id = def(&g.ev(), Native::DivFuel.name());
        let term = Term::app(
            Term::app(Term::app(Term::Def(id), Term::Var(2)), Term::Var(1)),
            Term::Var(0),
        );
        for natives in [true, false] {
            g.env.set_disable_natives(!natives);
            let ev = g.ev();
            for kf in 0..7 {
                for k in 0..10 {
                    for d in 0..5 {
                        for [fuel, n] in division_cases(&ev, kf, k) {
                            let env = [fuel, n, nat(d)];
                            let machine = call(&ev, id, &env);
                            let from_term = eval(&ev, &env, &term).unwrap();
                            let slow = reference::eval(&ev, &env, &term).unwrap();
                            let shown =
                                |v: &Value| format!("{:?}", reference::quote(&ev, 2, v).unwrap());
                            assert_eq!(shown(&machine), shown(&from_term), "{env:?}");
                            assert_eq!(
                                shown(&machine),
                                shown(&slow),
                                "Nat.divFuel({env:?}), natives {natives}"
                            );
                        }
                    }
                }
            }
        }
        g.env.set_disable_natives(false);
        let ev = g.ev();
        let big = BigUint::from(2u32).pow(128);
        let n = native::from_view(big.clone(), Some(Value::var(0)));
        let before = ev.machine.budget.total_work();
        let quotient = call(&ev, def(&ev, "Nat.div"), &[n.clone(), nat(2)]);
        let steps = ev.machine.budget.total_work() - before;
        assert!(steps < 1_000, "{steps} steps");
        let (q, rest) = native::view(&ev, &quotient).unwrap();
        assert_eq!(q, big / 2u32);
        assert!(rest.is_some(), "{quotient:?}");
        let div = Term::app(
            Term::app(Term::Def(def(&ev, "Nat.div")), Term::Var(1)),
            Term::Var(0),
        );
        let slow = reference::eval(&ev, &[n, nat(2)], &div).unwrap();
        assert!(conv(&ev, 1, &quotient, &slow).unwrap(), "{slow:?}");
    });
}

/// `*`'s shortcut, `(k + m) * n = k·n + m * n` for a number `n` and a stuck
/// `m`, gives the very value one step of `Nat.mul`'s definition gives over
/// the shortcut for `k - 1` (the same read-back, folded and in full, not only
/// an equal value; `Term` has no `==`, so its debug form is compared), so read-back and hashes can't tell them apart. With the
/// case tree's own result at `k = 0`, that's an induction over `k`. The
/// stuck parts: a variable, a stuck call (glued and not), a folded
/// `3 * x`; the `Succ`s as a compact `k + m`, as constructors, and mixed.
#[test]
fn the_mul_shortcut_is_one_step_of_the_definition() {
    with_big_stack(|| {
        let mut session = Session::new();
        let source = "def count: (n: Nat) → Nat\n  | Zero => 0\n  | Succ n => Succ (count n)\n";
        assert!(session.load("count.sw", source).is_ok());
        let g = &mut session.elab.kernel;
        let mul = def(&g.ev(), Native::Mul.name());
        let once = unfolded_once(g, Native::Mul);
        let count = def(&g.ev(), "count");
        let nat_type = g.env.builtins().nat.expect("`Nat` is bound");
        for glue in [false, true] {
            g.machine.glue.set(glue);
            let ev = g.ev();
            let bases = [
                Value::var(0),
                call(&ev, count, &[Value::var(0)]),
                call(&ev, mul, &[nat(3), Value::var(0)]),
            ];
            let big = native::nat_value(BIG.parse::<BigUint>().unwrap());
            for base in &bases {
                for k in 1..6u64 {
                    let ms = [
                        native::from_view(BigUint::from(k), Some(base.clone())),
                        succs(&ev, k, base.clone()),
                        Value::Ctor(
                            nat_type,
                            1,
                            vec![native::from_view(BigUint::from(k - 1), Some(base.clone()))]
                                .into(),
                        ),
                    ];
                    for m in &ms {
                        for n in [nat(0), nat(1), nat(3), big.clone()] {
                            let args = [m.clone(), n];
                            let fast = call(&ev, mul, &args);
                            let slow = call(&ev, once, &args);
                            let what = format!("glue {glue}, mul{args:?}");
                            same_result(&ev, &what, &fast, &slow);
                            assert_eq!(
                                format!("{:?}", quote(&ev, 1, &fast).unwrap()),
                                format!("{:?}", quote(&ev, 1, &slow).unwrap()),
                                "{what}: read back"
                            );
                            assert_eq!(
                                format!("{:?}", quote_folded(&ev, 1, &fast).unwrap()),
                                format!("{:?}", quote_folded(&ev, 1, &slow).unwrap()),
                                "{what}: read back folded"
                            );
                        }
                    }
                }
            }
        }
        g.machine.glue.set(false);
    });
}

#[test]
fn a_big_number_plus_an_unknown_stays_compact() {
    let session = Session::new();
    let g = &session.elab.ev();
    let big = native::nat_value(BigUint::from(10u32).pow(30));
    let sum = call(g, def(g, "Nat.add"), &[big, Value::var(0)]);
    assert!(matches!(sum, Value::NatAdd(..)), "{sum:?}");
    // Matching on it takes the `Succ` branch: `pred` takes one off.
    let pred = call(g, def(g, "Nat.pred"), std::slice::from_ref(&sum));
    let expected = native::from_view(BigUint::from(10u32).pow(30) - 1u32, Some(Value::var(0)));
    assert!(conv(g, 1, &pred, &expected).unwrap());
    assert!(!conv(g, 1, &pred, &sum).unwrap());
}

/// Loads `source` after the prelude, panicking with the rendered errors.
fn accepts(source: &str) {
    let mut session = Session::new();
    if let Err(diagnostics) = session.load("natives.sw", source) {
        let rendered: String = diagnostics
            .iter()
            .map(|d| stitchwort_driver::render::render(&session.sources, d, false))
            .collect();
        panic!("rejected:\n{rendered}");
    }
}

const BIG: &str = "1180591620717411303424"; // 2^70

/// `Nat.equalRefl` and `Nat.equalSound` have no natives: a cast into data
/// along a decided equation on numbers far too big to count down computes
/// while checking by rule K, which never looks at the proof, and the proofs
/// themselves are frozen (rule F) and equal by rule I.
#[test]
fn decided_equations_on_big_numbers_need_no_native() {
    accepts(&format!(
        "\
import Std (Bool, Nat)

def five (h: Nat.equal {BIG} {BIG} = True): Nat := J (y p => Nat) 5 (Nat.equalSound {BIG} {BIG} h)

theorem fiveIsFive ∀ (h: Nat.equal {BIG} {BIG} = True): five h = 5 := byComputing

theorem fiveFromRefl: five (Nat.equalRefl {BIG}) = 5 := byComputing
"
    ));
}

/// A copy of `op`'s definition, unfolding once to the same body, in which
/// the recursive calls go to the native `op`.
fn unfolded_once(g: &mut Kernel, op: Native) -> DefId {
    let id = def(&g.ev(), op.name());
    let d = g.def(id);
    let (ty, body, span) = (d.ty().clone(), d.body().cloned().unwrap(), d.span());
    let name = format!("{}Once", op.name());
    let copy = declare_def(
        g,
        &name.as_str().into(),
        &name.as_str().into(),
        &ty,
        d.theorem(),
        false,
        span,
    )
    .unwrap();
    define_def(g, copy, &body).unwrap();
    copy
}

/// On numbers too big for the definitions to count down, each native's whole
/// result is what one step of its definition gives, with the native for the
/// steps after it. With the comparison on small numbers, that's an induction:
/// the native agrees with its definition everywhere.
#[test]
fn natives_agree_with_one_step_of_their_definitions_on_big_numbers() {
    let mut session = Session::new();
    let g = &mut session.elab.kernel;
    let big = |s: &str| native::nat_value(s.parse::<BigUint>().unwrap());
    let b = BIG.parse::<BigUint>().unwrap();
    let numbers = [
        big("0"),
        big("1"),
        native::nat_value(b.clone()),
        native::nat_value(&b + 1u32),
        native::nat_value(&b * 3u32),
        big("340282366920938463463374607431768211457"), // 2^128 + 1
    ];
    for op in Native::ALL {
        let id = def(&g.ev(), op.name());
        let once = unfolded_once(g, op);
        let mut inputs: Vec<Vec<Value>> = Vec::new();
        match op.arity() {
            2 => {
                for m in &numbers {
                    for n in &numbers {
                        inputs.push(vec![m.clone(), n.clone()]);
                    }
                }
            }
            3 => {
                for a in &numbers {
                    for (n, d) in [(&b, 7u32), (&b, 1), (&b, 0)] {
                        inputs.push(vec![a.clone(), native::nat_value(n.clone()), nat(d.into())]);
                    }
                }
            }
            n => panic!("no inputs for {n} numbers"),
        }
        for nums in inputs {
            let fast = call(&g.ev(), id, &nums);
            let slow = call(&g.ev(), once, &nums);
            same_result(&g.ev(), &format!("{}{nums:?}", op.name()), &fast, &slow);
        }
    }
}

/// Documented behaviour (SW-6111 review, F3): `f a + 1` is a native's call
/// once `f a` is a glued call, so unifying it with `f 3 + 1` compares the
/// two calls of `f` by their arguments first and solves `a := 3`, as it
/// would in any other position (`Cons (f a) xs` against `Cons (f 3) xs`),
/// even though `f` ignores its argument. Before lazy natives both sides
/// ran to `1` and `a` was left unsolved (`E-UNSOLVED`).
#[test]
fn a_call_under_succ_solves_unknowns_in_its_arguments() {
    let source = "\
def f (n: Nat): Nat := 0

def whichA [a: Nat] (h: f a + 1 = f 3 + 1): Nat := a

def picked: Nat := whichA byComputing

theorem pickedIsThree: picked = 3 := byComputing
";
    let mut session = Session::new();
    if let Err(errors) = session.load("test.sw", source) {
        panic!("{errors:#?}");
    }
}

/// The row eliminators the evaluator takes straight to their reduct at the
/// pure row (`row_shortcut.rs`, SW-7230) have their shortcut in the real
/// library, so its pins and arities hold.
#[test]
fn the_row_eliminators_have_their_pure_row_shortcut() {
    let session = Session::new();
    let g = &session.elab.ev();
    for name in [
        "Effect.bindIn",
        "Effect.bindDv",
        "Effect.doneIn",
        "Effect.doneD",
    ] {
        let id = def(g, name);
        assert!(
            g.env.builtins().row_shortcut(id).is_some(),
            "`{name}` has no shortcut"
        );
    }
    let lift = def(g, "Effect.liftD");
    assert!(g.env.builtins().row_shortcut(lift).is_none());
}

/// The core with `Effect.bindIn`'s empty row clause written through a
/// lambda: the same function by another term, which its pin doesn't accept.
fn prelude_with_changed_bind_in() -> String {
    let from = "  | Empty, computation, next => next computation\n  \
                | Ops _ _, computation, next => bind computation next\n";
    let to = "  | Empty, computation, next => (x => next x) computation\n  \
              | Ops _ _, computation, next => bind computation next\n";
    assert!(
        prelude().contains(from),
        "the core has no `bindIn` as `from`"
    );
    prelude().replacen(from, to, 1)
}

/// A changed `Effect.bindIn` is refused at its registration, by its pin
/// (SW-7230 review, F4): the shortcut computes the case tree's result only
/// for the definition it was written against.
#[test]
fn a_changed_bind_in_is_refused_with_e_builtin() {
    let Err(report) = Session::try_with_prelude(&prelude_with_changed_bind_in()) else {
        panic!("a core with a changed `Effect.bindIn` loads");
    };
    assert!(
        report.contains("E-BUILTIN") && report.contains("Effect.bindIn"),
        "{report}"
    );
}

/// Where stale pins fall back to the definition as written, a changed
/// `Effect.bindIn` binds with no shortcut, and the unchanged eliminators
/// keep theirs only if their own pins hold (they don't mention `bindIn`'s
/// body, so they do).
#[test]
fn a_changed_bind_in_that_falls_back_binds_no_shortcut() {
    let session = Session::with_prelude_falling_back(&prelude_with_changed_bind_in());
    let g = &session.elab.ev();
    let bind_in = def(g, "Effect.bindIn");
    assert!(g.env.builtins().row_shortcut(bind_in).is_none());
    let done_in = def(g, "Effect.doneIn");
    assert!(g.env.builtins().row_shortcut(done_in).is_some());
}

/// The shortcut gives what the case tree gives, read back the same, at the
/// pure row (where it fires) and where it doesn't: a row with abilities, a
/// row or divergence not yet known, and `MayDiverge`.
#[test]
fn row_shortcuts_agree_with_the_case_trees() {
    use stitchwort_core::registry::Builtin;
    let mut session = Session::new();
    let g = &mut session.elab.kernel;
    let r = g.env.registry();
    let ctor = |b: Builtin| {
        let (d, c) = r.ctor(b).expect("bound");
        move |fields: Vec<Value>| Value::Ctor(d, c, fields.into())
    };
    let empty = ctor(Builtin::RowEmpty)(vec![]);
    let ops = ctor(Builtin::RowOps)(vec![Value::var(0), Value::var(1)]);
    let total = ctor(Builtin::DivTotal)(vec![]);
    let may = ctor(Builtin::DivMay)(vec![]);
    let nat_ty = eval(
        &g.ev(),
        &[],
        &Term::Data(g.env.builtins().nat.unwrap(), vec![]),
    )
    .unwrap();
    // A continuation not yet known, so its application is a neutral call
    // and turning the natives off changes nothing but the shortcut.
    let next = Value::var(5);
    let rows = [empty, ops, Value::var(2)];
    let divs = [total, may, Value::var(3)];
    // A computation that is a number only at the pure row; elsewhere one
    // not yet known, so no case tree takes an ill-typed value apart.
    let comp = |row: usize, div: usize| {
        if row == 0 && div == 0 {
            nat(4)
        } else {
            Value::var(4)
        }
    };
    let mut cases: Vec<(&str, Vec<Value>)> = Vec::new();
    for (ri, row) in rows.iter().enumerate() {
        cases.push((
            "Effect.bindIn",
            vec![
                nat_ty.clone(),
                nat_ty.clone(),
                row.clone(),
                comp(ri, 0),
                next.clone(),
            ],
        ));
        cases.push(("Effect.doneIn", vec![nat_ty.clone(), row.clone(), nat(4)]));
        for (di, d) in divs.iter().enumerate() {
            cases.push((
                "Effect.bindDv",
                vec![
                    nat_ty.clone(),
                    nat_ty.clone(),
                    d.clone(),
                    row.clone(),
                    comp(ri, di),
                    next.clone(),
                ],
            ));
            cases.push((
                "Effect.doneD",
                vec![nat_ty.clone(), d.clone(), row.clone(), nat(4)],
            ));
        }
    }
    // Over-applied: a bind or done whose result is a function, applied to
    // one more argument; and `bindIn` short of its arity, a neutral call.
    let [empty, total] = [rows[0].clone(), divs[0].clone()];
    cases.push((
        "Effect.bindIn",
        vec![
            nat_ty.clone(),
            nat_ty.clone(),
            empty.clone(),
            nat(1),
            Value::var(6),
            nat(3),
        ],
    ));
    cases.push((
        "Effect.doneD",
        vec![
            nat_ty.clone(),
            total.clone(),
            empty.clone(),
            next.clone(),
            nat(3),
        ],
    ));
    cases.push((
        "Effect.bindIn",
        vec![nat_ty.clone(), nat_ty.clone(), empty.clone(), nat(1)],
    ));
    for (name, args) in &cases {
        agree(g, name, args);
    }
    // The shortcut fires: at the pure row a bind costs fewer steps than its
    // case trees (so the agreement above isn't met by never firing).
    let id = def(&g.ev(), "Effect.bindDv");
    let pure = vec![nat_ty.clone(), nat_ty, total, empty, nat(4), next];
    let steps = |g: &mut Kernel, natives: bool| {
        g.env.set_disable_natives(!natives);
        let before = g.machine.budget.total_work();
        call(&g.ev(), id, &pure);
        g.env.set_disable_natives(false);
        g.machine.budget.total_work() - before
    };
    let (fast, slow) = (steps(g, true), steps(g, false));
    assert!(fast < slow, "shortcut {fast} steps, case trees {slow}");
}

/// `name` applied to `args` gives the same with the shortcut as with the
/// case trees (natives off), with gluing off and on: forced and read back,
/// and, gluing, read back folded before forcing.
fn agree(g: &mut Kernel, name: &str, args: &[Value]) {
    let id = def(&g.ev(), name);
    for glue in [false, true] {
        let was = g.machine.glue.replace(glue);
        let run = |g: &mut Kernel, natives: bool| {
            g.env.set_disable_natives(!natives);
            let ev = g.ev();
            let unforced = args
                .iter()
                .fold(eval(&ev, &[], &Term::Def(id)).unwrap(), |f, arg| {
                    apply(&ev, f, arg.clone()).unwrap()
                });
            let folded = quote_folded(&ev, 7, &unforced).unwrap();
            let forced = quote(&ev, 7, &force(&ev, unforced).unwrap()).unwrap();
            g.env.set_disable_natives(false);
            format!("{folded:?}\n{forced:?}")
        };
        let (fast, slow) = (run(g, true), run(g, false));
        g.machine.glue.set(was);
        assert_eq!(
            fast, slow,
            "{name}{args:?}, glue {glue}: shortcut and case tree differ"
        );
    }
}

/// The prelude with `extra` after it, elaborated as the prelude (so it may
/// name the effect library's internals), and the error codes it gave.
fn prelude_with(extra: &str) -> (Elaborator, Vec<&'static str>) {
    let source: &'static str = Box::leak(format!("{}\n{extra}", prelude()).into_boxed_str());
    let mut sources = SourceMap::new();
    let file = sources.add("<prelude>", source);
    let module = parse_module(file, source).expect("parses");
    let mut elab = Elaborator::new();
    elab.set_loading_prelude(true);
    let diagnostics = elab.elaborate_module(&module);
    let errors = diagnostics
        .into_iter()
        .map(|d| d.code)
        .filter(|c| c.starts_with("E-"))
        .collect();
    (elab, errors)
}

/// In the `Ops` arm of a `match` on a signature's row `{e}`, the arm is
/// checked against `Comp op res t` and is still code in the row: a call of
/// the effectful `f` as a tuple component or as an argument is run first,
/// as in the `{e}` body around the `match`, and another function over
/// `{e}` is called without naming its row (SW-7252: `E-TYPE-MISMATCH`
/// before, `f x` taken as a `Comp op res Nat` value; `std/Map/Map.sw`'s
/// effectful arms needed helpers called with `[e := Ops op res]`). A row
/// passed explicitly, `(row: Effects)`, still has its `Ops` arm build the
/// tree itself, as the core's `doneIn` above does.
#[test]
fn an_ops_arm_of_a_row_match_sequences_effectful_calls() {
    let (_, errors) = prelude_with(
        "def Effect.probeTuple (x: Nat) (f: Nat → {e} Nat): {e} Pair Nat Nat := match e with\n  \
         | Effect.Effects.Empty => (x, f x)\n  \
         | Effect.Effects.Ops _ _ => (x, f x)\n\n\
         def Effect.probeArg (x: Nat) (f: Nat → {e} Nat): {e} Nat := match e with\n  \
         | Effect.Effects.Empty => Nat.Succ (f x)\n  \
         | Effect.Effects.Ops _ _ => Nat.Succ (f x)\n\n\
         def Effect.probeCall (x: Nat) (f: Nat → {e} Nat): {e} Nat := match e with\n  \
         | Effect.Effects.Empty => f x\n  \
         | Effect.Effects.Ops _ _ => Effect.probeArg x f\n\n\
         def Effect.probeTree [a: Type] (row: Effect.Effects) (x: a): Effect.CompIn row a := match row with\n  \
         | Effect.Effects.Empty => x\n  \
         | Effect.Effects.Ops _ _ => Effect.Comp.Done x\n",
    );
    assert_eq!(errors, Vec::<&str>::new());
}

/// One step of unfolding (`unfold_once`) is the case tree's, not the
/// pure-row shortcut's: `bindDv Total Empty c k` steps to the call `bindIn
/// Empty c k`, so the unifier, meeting it against a `bindIn` call with an
/// unknown argument, fills the unknown from it (SW-7230 review, F1:
/// `E-UNSOLVED` for `probeLem`'s `a` while `unfold_once` took the shortcut).
#[test]
fn a_one_step_unfolding_of_a_pure_row_bind_meets_bind_in() {
    let (_, errors) = prelude_with(
        "theorem Effect.probeLem [a: Type] (p: Nat → Prop) (c: a)\n    \
         (h: p (Effect.bindIn Effect.Effects.Empty c (x => 0))): p 0 := h\n\n\
         theorem Effect.probeUse (p: Nat → Prop)\n    \
         (h: p (Effect.bindDv Effect.Divergence.Total Effect.Effects.Empty (Nil: List Nat) (xs => 0))): p 0 :=\n  \
         Effect.probeLem p _ h\n",
    );
    assert_eq!(errors, Vec::<&str>::new());
}

/// A row that is `Empty` only once a glued call is forced: the shortcut
/// declines (it forces nothing) and the case tree forces it, with the same
/// result either way.
#[test]
fn a_row_empty_only_after_forcing_agrees_with_the_case_trees() {
    use stitchwort_core::registry::Builtin;
    let (mut elab, errors) = prelude_with(
        "def Effect.probeRow: (n: Nat) → Effect.Effects\n  \
         | Zero => Effect.Effects.Empty\n  \
         | Succ _ => Effect.Effects.Empty\n",
    );
    assert_eq!(errors, Vec::<&str>::new());
    let g = &mut elab.kernel;
    let r = g.env.registry();
    let (d, c) = r.ctor(Builtin::DivTotal).unwrap();
    let total = Value::Ctor(d, c, vec![].into());
    let nat_ty = eval(
        &g.ev(),
        &[],
        &Term::Data(g.env.builtins().nat.unwrap(), vec![]),
    )
    .unwrap();
    let was = g.machine.glue.replace(true);
    let ev = g.ev();
    let row = apply(
        &ev,
        eval(&ev, &[], &Term::Def(def(&ev, "Effect.probeRow"))).unwrap(),
        nat(0),
    )
    .unwrap();
    assert!(matches!(row, Value::Call(..)), "a glued call: {row:?}");
    let next = Value::var(5);
    g.machine.glue.set(was);
    agree(
        g,
        "Effect.bindDv",
        &[
            nat_ty.clone(),
            nat_ty.clone(),
            total.clone(),
            row.clone(),
            nat(4),
            next,
        ],
    );
    agree(g, "Effect.doneD", &[nat_ty, total, row, nat(4)]);
}
