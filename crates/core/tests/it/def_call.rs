//! The edges of `def_call` (SW-6505, SW-7229): a definition applied to
//! several arguments is one call up to eight arguments and its arity, a
//! partial call completes later, and a running program erases a non-quick
//! argument to an erased parameter. The position-sensitive tests (SW-7253)
//! pass distinct constructors of `Tag`, quick when written as they are and
//! not quick when applied to `idTag`, so an argument landing in another
//! position shows.

use crate::common::*;
use std::rc::Rc;
use stitchwort_core::check::{self, infer_closed};
use stitchwort_core::value::{apply, eval, quote};
use stitchwort_core::{DataId, DefId, Icit, Kernel, Sort, Term};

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

/// The prelude with a data type `Tag` of nine nullary constructors `T0`
/// ... `T8` (quick to evaluate) and `idTag : Tag -> Tag`.
struct Tags {
    p: Prelude,
    tag: DataId,
    id_tag: DefId,
}

impl Tags {
    fn new() -> Self {
        let mut p = Prelude::new();
        let tag = data(&mut p.g, "Tag", vec![], Sort::Type(0));
        let ctors = (0..9).map(|k| ctor(&format!("T{k}"), vec![])).collect();
        check::define_ctors(&mut p.g, tag, ctors).expect("Tag");
        let tag_ty = Term::Data(tag, vec![]);
        let id_tag = define(
            &mut p.g,
            "idTag",
            arrow(tag_ty.clone(), tag_ty),
            lam("t", v(0)),
        )
        .expect("idTag");
        Tags { p, tag, id_tag }
    }

    fn ty(&self) -> Term {
        Term::Data(self.tag, vec![])
    }

    fn list_ty(&self) -> Term {
        Term::data(self.p.list, vec![self.ty()])
    }

    /// `Tk`: quick.
    fn quick(&self, k: usize) -> Term {
        Term::Ctor(self.tag, k, vec![])
    }

    /// `idTag Tk`: not quick.
    fn slow(&self, k: usize) -> Term {
        app(Term::Def(self.id_tag), [self.quick(k)])
    }

    /// The arguments `T0`, `T1`, ... of a call, the ones marked `slow` not
    /// quick.
    fn args(&self, slow: &[bool]) -> Vec<Term> {
        (0..slow.len())
            .map(|k| if slow[k] { self.slow(k) } else { self.quick(k) })
            .collect()
    }

    /// `arity` parameters of `Tag` and the result `List Tag`.
    fn tuple_ty(&self, arity: usize) -> Term {
        (0..arity).fold(self.list_ty(), |acc, _| arrow(self.ty(), acc))
    }

    /// Defines `name : Tag -> ... -> List Tag` (`arity` parameters) as the
    /// list of its parameters in order.
    fn define_tuple(&mut self, name: &str, arity: usize) -> DefId {
        let nil = Term::ctor(self.p.list, 0, vec![]);
        let body = (0..arity).fold(nil, |tail, ix| {
            Term::ctor(self.p.list, 1, vec![v(ix), tail])
        });
        let body = (0..arity).fold(body, |body, _| lam("x", body));
        let ty = self.tuple_ty(arity);
        define(&mut self.p.g, name, ty, body).expect("tuple definition")
    }

    /// The indices of the constructors in the list `term` evaluates to.
    /// Read back, a constructor's fields can still be unevaluated calls, so
    /// each element is evaluated too.
    fn tags_of(&self, term: &Term) -> Vec<usize> {
        let g = &self.p.g;
        let mut out = Vec::new();
        let mut cur = run(g, term);
        while let Term::Ctor(_, 1, args) = cur.strip_loc() {
            let head = run(g, &args[0]);
            let Term::Ctor(_, k, fields) = head.strip_loc() else {
                panic!("a tag: {head:?}")
            };
            assert!(fields.is_empty());
            out.push(*k);
            let tail = run(g, &args[1]);
            cur = tail;
        }
        assert!(
            matches!(cur.strip_loc(), Term::Ctor(_, 0, _)),
            "Nil: {cur:?}"
        );
        out
    }
}

/// Evaluates `term` without checking it first, so that the locations and
/// annotations in it reach the evaluator.
fn run(g: &Kernel, term: &Term) -> Term {
    let value = eval(&g.ev(), &[], term).unwrap();
    quote(&g.ev(), 0, &value).unwrap()
}

/// Which arguments are non-quick, for a call of `n` arguments: all, the
/// first only, the last only, a middle one only, alternating from the
/// first, alternating from the second.
fn patterns(n: usize) -> Vec<(&'static str, Vec<bool>)> {
    vec![
        ("all", vec![true; n]),
        ("none", vec![false; n]),
        ("first only", (0..n).map(|k| k == 0).collect()),
        ("last only", (0..n).map(|k| k == n - 1).collect()),
        ("a middle one only", (0..n).map(|k| k == n / 2).collect()),
        ("alternating", (0..n).map(|k| k % 2 == 0).collect()),
        (
            "alternating, from the second",
            (0..n).map(|k| k % 2 == 1).collect(),
        ),
    ]
}

#[test]
fn a_non_quick_argument_lands_in_its_own_position() {
    let mut t = Tags::new();
    for arity in [2, 3, 8] {
        let f = t.define_tuple(&format!("tuple{arity}"), arity);
        for (name, slow) in patterns(arity) {
            let term = app(Term::Def(f), t.args(&slow));
            let expected: Vec<usize> = (0..arity).collect();
            assert_eq!(
                t.tags_of(&term),
                expected,
                "arity {arity}, non-quick: {name}"
            );
        }
    }
}

/// How `wrapped_call` wraps its applications.
#[derive(Clone, Copy, Debug)]
enum Wrap {
    Loc,
    Ann,
}

/// `f args` with every application, and the `Def`, wrapped in a location or
/// an annotation of its type.
fn wrapped_call(t: &Tags, f: DefId, args: Vec<Term>, wrap: Wrap) -> Term {
    let arity = args.len();
    let wrap_at = |term: Term, applied: usize| match wrap {
        Wrap::Loc => Term::Loc(span(), Rc::new(term)),
        Wrap::Ann => {
            let ty = (applied..arity).fold(t.list_ty(), |acc, _| arrow(t.ty(), acc));
            Term::Ann(Rc::new(term), Rc::new(ty))
        }
    };
    let mut term = wrap_at(Term::Def(f), 0);
    for (k, arg) in args.into_iter().enumerate() {
        term = wrap_at(Term::app(term, arg), k + 1);
    }
    term
}

#[test]
fn a_call_through_locations_and_annotations_takes_the_same_arguments() {
    let mut t = Tags::new();
    for arity in [2, 3, 8] {
        let f = t.define_tuple(&format!("tuple{arity}"), arity);
        for wrap in [Wrap::Loc, Wrap::Ann] {
            for (name, slow) in patterns(arity) {
                let term = wrapped_call(&t, f, t.args(&slow), wrap);
                let expected: Vec<usize> = (0..arity).collect();
                assert_eq!(
                    t.tags_of(&term),
                    expected,
                    "arity {arity}, {wrap:?}, non-quick: {name}"
                );
            }
        }
    }
}

/// The arguments of the stuck call in the body of the function `term`, in
/// order, each with its icity: a constructor's index, or `None` for the
/// function's own variable.
fn read_back_args(term: &Term) -> Vec<(Option<usize>, Icit)> {
    let Term::Lam(_, _, body, _) = term.strip_loc() else {
        panic!("a function: {term:?}")
    };
    let mut cur = body.strip_loc();
    let mut args = Vec::new();
    while let Term::App(h, a, icit) = cur {
        let tag = match a.strip_loc() {
            Term::Ctor(_, k, _) => Some(*k),
            Term::Var(_) => None,
            other => panic!("a tag or the variable: {other:?}"),
        };
        args.push((tag, *icit));
        cur = h.strip_loc();
    }
    assert!(matches!(cur, Term::Def(_)), "a stuck call of a definition");
    args.reverse();
    args
}

#[test]
fn a_stuck_call_reads_back_with_each_arguments_icity() {
    let mut t = Tags::new();
    let (nat, tag) = (t.p.nat_ty(), t.ty());
    // Each takes a `Nat` it matches on, in the first or the last position,
    // and `{b}` is implicit.
    let on_first_ty = pi(
        "a",
        nat.clone(),
        ipi(
            "b",
            tag.clone(),
            pi("c", tag.clone(), pi("n", tag.clone(), tag.clone())),
        ),
    );
    let on_last_ty = pi(
        "a",
        tag.clone(),
        ipi(
            "b",
            tag.clone(),
            pi("c", tag.clone(), pi("n", nat.clone(), tag.clone())),
        ),
    );
    let nat_data = t.p.nat;
    let zero = t.quick(0);
    let body = |scrutinee: usize| {
        lam(
            "a",
            ilam(
                "b",
                lam(
                    "c",
                    lam(
                        "n",
                        case(
                            scrutinee,
                            nat_data,
                            vec![(vec![], zero.clone()), (vec!["m"], zero.clone())],
                        ),
                    ),
                ),
            ),
        )
    };
    let (first_body, last_body) = (body(3), body(0));
    let on_first = define(&mut t.p.g, "onFirst", on_first_ty, first_body).expect("onFirst");
    let on_last = define(&mut t.p.g, "onLast", on_last_ty, last_body).expect("onLast");

    // Stuck on the first argument, so the last is the call's `DefCallLast`,
    // then stuck on the last, so the first three are non-quick before it.
    let first = lam(
        "x",
        Term::app(
            Term::app(
                Term::app_icit(
                    Term::app(Term::Def(on_first), v(0)),
                    t.slow(1),
                    Icit::Implicit,
                ),
                t.slow(2),
            ),
            t.slow(3),
        ),
    );
    let last = lam(
        "x",
        Term::app(
            Term::app(
                Term::app_icit(
                    Term::app(Term::Def(on_last), t.slow(0)),
                    t.slow(1),
                    Icit::Implicit,
                ),
                t.slow(2),
            ),
            v(0),
        ),
    );
    assert_eq!(
        read_back_args(&run(&t.p.g, &first)),
        [
            (None, Icit::Explicit),
            (Some(1), Icit::Implicit),
            (Some(2), Icit::Explicit),
            (Some(3), Icit::Explicit),
        ]
    );
    assert_eq!(
        read_back_args(&run(&t.p.g, &last)),
        [
            (Some(0), Icit::Explicit),
            (Some(1), Icit::Implicit),
            (Some(2), Icit::Explicit),
            (None, Icit::Explicit),
        ]
    );
}

#[test]
fn nine_non_quick_arguments_are_taken_in_order() {
    let mut t = Tags::new();
    let f9 = t.define_tuple("tuple9", 9);
    let expected: Vec<usize> = (0..9).collect();
    let args = t.args(&[true; 9]);
    let term = app(Term::Def(f9), args.clone());
    assert_eq!(t.tags_of(&term), expected, "one term");

    // The first eight as one call, the ninth applied to its result.
    let g = t.p.g.ev();
    let partial = eval(&g, &[], &app(Term::Def(f9), args[..8].to_vec())).unwrap();
    let ninth = eval(&g, &[], &args[8]).unwrap();
    let result = quote(&g, 0, &apply(&g, partial, ninth).unwrap()).unwrap();
    assert_eq!(t.tags_of(&result), expected, "eight, then the ninth");
}

#[test]
fn a_running_program_erases_arguments_among_non_quick_ones() {
    let mut t = Tags::new();
    let id_type =
        define(&mut t.p.g, "IdType", arrow(ty(), ty()), lam("A", v(0))).expect("IdType checks");
    let nil = Term::ctor(t.p.list, 0, vec![]);
    let cons = |h: Term, tail: Term| Term::ctor(t.p.list, 1, vec![h, tail]);
    let tag = t.ty();

    // `pairs A n B m = [n, m]`: the first and third parameters are erased.
    let pairs_ty = pi(
        "A",
        ty(),
        pi(
            "n",
            tag.clone(),
            pi("B", ty(), pi("m", tag.clone(), t.list_ty())),
        ),
    );
    let pairs_body = lam(
        "A",
        lam("n", lam("B", lam("m", cons(v(2), cons(v(0), nil.clone()))))),
    );
    let pairs = define(&mut t.p.g, "pairs", pairs_ty, pairs_body).expect("pairs checks");
    let erasure = stitchwort_core::erase::of_def(&t.p.g.ev(), pairs).expect("pairs is final");
    assert_eq!(&*erasure.params, &[true, false, true, false]);

    // `lastErased n m B = [n, m]`: the last parameter is erased.
    let last_ty = pi(
        "n",
        tag.clone(),
        pi("m", tag.clone(), pi("B", ty(), t.list_ty())),
    );
    let last_body = lam("n", lam("m", lam("B", cons(v(2), cons(v(1), nil)))));
    let last = define(&mut t.p.g, "lastErased", last_ty, last_body).expect("lastErased checks");
    let erasure = stitchwort_core::erase::of_def(&t.p.g.ev(), last).expect("lastErased is final");
    assert_eq!(&*erasure.params, &[false, false, true]);

    let slow_ty = || app(Term::Def(id_type), [tag.clone()]);
    let calls = [
        app(
            Term::Def(pairs),
            [slow_ty(), t.slow(1), slow_ty(), t.slow(2)],
        ),
        app(Term::Def(last), [t.slow(1), t.slow(2), slow_ty()]),
    ];
    for term in &calls {
        assert_eq!(t.tags_of(term), [1, 2], "plain");
    }
    let _running = t.p.g.machine.erasure.running();
    for term in &calls {
        assert_eq!(t.tags_of(term), [1, 2], "running");
    }
}

/// A call whose arguments after a non-quick one are all quick or erased
/// waits for it without the environment, the later ones already in the
/// spine (SW-7254): each still lands in its own position, in every mix.
#[test]
fn arguments_after_the_last_non_quick_one_land_in_their_own_positions() {
    let mut t = Tags::new();
    let id_type =
        define(&mut t.p.g, "IdType", arrow(ty(), ty()), lam("A", v(0))).expect("IdType checks");
    let nil = Term::ctor(t.p.list, 0, vec![]);
    let cons = |h: Term, tail: Term| Term::ctor(t.p.list, 1, vec![h, tail]);
    let tag = t.ty();

    // `spread n A m B k = [n, m, k]`: the second and fourth parameters are
    // erased.
    let spread_ty = pi(
        "n",
        tag.clone(),
        pi(
            "A",
            ty(),
            pi(
                "m",
                tag.clone(),
                pi("B", ty(), pi("k", tag.clone(), t.list_ty())),
            ),
        ),
    );
    let spread_body = lam(
        "n",
        lam(
            "A",
            lam(
                "m",
                lam(
                    "B",
                    lam("k", cons(v(4), cons(v(2), cons(v(0), nil.clone())))),
                ),
            ),
        ),
    );
    let spread = define(&mut t.p.g, "spread", spread_ty, spread_body).expect("spread checks");
    let erasure = stitchwort_core::erase::of_def(&t.p.g.ev(), spread).expect("spread is final");
    assert_eq!(&*erasure.params, &[false, true, false, true, false]);

    let slow_ty = || app(Term::Def(id_type), [tag.clone()]);
    let tag_arg = |k: usize, slow: bool| if slow { t.slow(k) } else { t.quick(k) };
    let calls: Vec<(Vec<bool>, Term)> = (0..8)
        .map(|bits: usize| {
            let slow: Vec<bool> = (0..3).map(|k| bits & (1 << k) != 0).collect();
            let args = [
                tag_arg(1, slow[0]),
                slow_ty(),
                tag_arg(2, slow[1]),
                slow_ty(),
                tag_arg(3, slow[2]),
            ];
            (slow, app(Term::Def(spread), args))
        })
        .collect();
    for (slow, term) in &calls {
        assert_eq!(
            t.tags_of(term),
            [1, 2, 3],
            "plain, non-quick tags: {slow:?}"
        );
    }
    let _running = t.p.g.machine.erasure.running();
    for (slow, term) in &calls {
        assert_eq!(
            t.tags_of(term),
            [1, 2, 3],
            "running, non-quick tags: {slow:?}"
        );
    }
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

/// A list of the terms.
fn list_of(t: &Tags, items: Vec<Term>) -> Term {
    let nil = Term::ctor(t.p.list, 0, vec![]);
    items
        .into_iter()
        .rev()
        .fold(nil, |tail, item| Term::ctor(t.p.list, 1, vec![item, tail]))
}

/// A trailing argument that is a function using the caller's environment is
/// a closure made before the earlier non-quick arguments are evaluated
/// (SW-7262; SW-7254 review, N2). `with3 a b k = b :: k a`, called as
/// `with3 a b (y => [y, x])` under `x => ...`: the result `[b, a, x]` holds
/// only if the closure made early captured the right environment. Catches a
/// closure made over the environment of another frame, or one that no longer
/// has the caller's variable when the definition calls it.
#[test]
fn a_trailing_function_using_the_environment_sees_it_when_called() {
    let mut t = Tags::new();
    let ty = t.ty();
    let with3_ty = arrow(
        ty.clone(),
        arrow(
            ty.clone(),
            arrow(arrow(ty.clone(), t.list_ty()), t.list_ty()),
        ),
    );
    let cons = Term::ctor(t.p.list, 1, vec![v(1), app(v(0), [v(2)])]);
    let with3 = define(
        &mut t.p.g,
        "with3",
        with3_ty,
        lam("a", lam("b", lam("k", cons))),
    )
    .expect("with3");
    let k = |t: &Tags| lam("y", list_of(t, vec![v(0), v(1)]));
    for (name, first_slow, second_slow, locate) in [
        ("first non-quick", true, false, false),
        ("second non-quick", false, true, false),
        ("both non-quick", true, true, false),
        (
            "first non-quick, function under a location",
            true,
            false,
            true,
        ),
    ] {
        let a = if first_slow { t.slow(1) } else { t.quick(1) };
        let b = if second_slow { t.slow(3) } else { t.quick(3) };
        let k = if locate {
            Term::Loc(span(), Rc::new(k(&t)))
        } else {
            k(&t)
        };
        let term = app(lam("x", app(Term::Def(with3), [a, b, k])), [t.quick(2)]);
        assert_eq!(t.tags_of(&term), [3, 1, 2], "{name}");
    }
}

/// How `wrapped_args` wraps each argument.
#[derive(Clone, Copy, Debug)]
enum ArgWrap {
    Loc,
    Ann,
}

/// Arguments under a location are as quick as without one, and under an
/// annotation they are evaluated, wherever they sit, with the applications
/// around them wrapped too (SW-7262; SW-7254 review, N2). Catches a
/// location or annotation around a trailing argument sending it to the wrong
/// position, or a quick argument under a location not being taken as quick
/// (so the placeholder lands in the wrong place).
#[test]
fn arguments_under_locations_and_annotations_land_in_their_positions() {
    let mut t = Tags::new();
    for arity in [2, 3, 8] {
        let f = t.define_tuple(&format!("tuple{arity}"), arity);
        let expected: Vec<usize> = (0..arity).collect();
        for call_wrap in [Wrap::Loc, Wrap::Ann] {
            for arg_wrap in [ArgWrap::Loc, ArgWrap::Ann] {
                for (name, slow) in patterns(arity) {
                    let args = t
                        .args(&slow)
                        .into_iter()
                        .map(|arg| match arg_wrap {
                            ArgWrap::Loc => Term::Loc(span(), Rc::new(arg)),
                            ArgWrap::Ann => Term::Ann(Rc::new(arg), Rc::new(t.ty())),
                        })
                        .collect();
                    let term = wrapped_call(&t, f, args, call_wrap);
                    assert_eq!(
                        t.tags_of(&term),
                        expected,
                        "arity {arity}, call {call_wrap:?}, arguments {arg_wrap:?}, non-quick: {name}"
                    );
                }
            }
        }
    }
}

/// Eight arguments, the first not quick and the seven after it distinct
/// quick ones that are not the constructors in order (SW-7262; SW-7254
/// review, N2): all seven are taken before the first is evaluated and each
/// must end in its own position. Catches a later argument's value written
/// into a neighbouring slot, or the eighth lost at the call's limit.
#[test]
fn eight_arguments_with_the_first_non_quick_keep_seven_distinct_quick_ones() {
    let mut t = Tags::new();
    let f = t.define_tuple("tuple8", 8);
    let which = |j: usize| (2 * j + 1) % 9;
    let mut args = vec![t.slow(which(0))];
    args.extend((1..8).map(|j| t.quick(which(j))));
    let expected: Vec<usize> = (0..8).map(which).collect();
    let mut distinct = expected.clone();
    distinct.sort_unstable();
    distinct.dedup();
    assert_eq!(distinct.len(), 8, "the test's own arguments are distinct");
    assert_eq!(t.tags_of(&app(Term::Def(f), args)), expected);
}

/// A call stuck on its first argument, whose later arguments, an implicit
/// one among them, were taken early (`DefCallLast`), reads back with every
/// argument in place and each icity kept (SW-7262; SW-7254 review, N2).
/// Catches the placeholder taking the wrong icity, or a later argument's
/// icity being read from the wrong application, in the neutral that the
/// frame leaves behind.
#[test]
fn a_stuck_call_through_a_waiting_frame_reads_back_with_mixed_icity() {
    let mut t = Tags::new();
    let (nat, tag) = (t.p.nat_ty(), t.ty());
    let id_nat = define(
        &mut t.p.g,
        "idNat",
        arrow(nat.clone(), nat.clone()),
        lam("x", v(0)),
    )
    .expect("idNat");
    let on_first_ty = pi(
        "a",
        nat.clone(),
        ipi(
            "b",
            tag.clone(),
            pi("c", tag.clone(), pi("n", tag.clone(), tag.clone())),
        ),
    );
    let on_last_ty = pi(
        "a",
        tag.clone(),
        ipi(
            "b",
            tag.clone(),
            pi("c", tag.clone(), pi("n", nat.clone(), tag.clone())),
        ),
    );
    let nat_data = t.p.nat;
    let zero = t.quick(0);
    let body = |scrutinee: usize| {
        lam(
            "a",
            ilam(
                "b",
                lam(
                    "c",
                    lam(
                        "n",
                        case(
                            scrutinee,
                            nat_data,
                            vec![(vec![], zero.clone()), (vec!["m"], zero.clone())],
                        ),
                    ),
                ),
            ),
        )
    };
    let (first_body, last_body) = (body(3), body(0));
    let stuck_first = define(&mut t.p.g, "stuckFirst", on_first_ty, first_body).expect("first");
    let stuck_last = define(&mut t.p.g, "stuckLast", on_last_ty, last_body).expect("last");

    // `x => stuckFirst (idNat x) {T1} T2 T3`: the first is the one argument to
    // evaluate, the other three, the implicit one among them, wait behind it.
    let first = lam(
        "x",
        Term::app(
            Term::app(
                Term::app_icit(
                    Term::app(Term::Def(stuck_first), app(Term::Def(id_nat), [v(0)])),
                    t.quick(1),
                    Icit::Implicit,
                ),
                t.quick(2),
            ),
            t.quick(3),
        ),
    );
    // `x => stuckLast (idTag T0) {T1} T2 x`: the first is evaluated, then the
    // rest, the variable last, are taken.
    let last = lam(
        "x",
        Term::app(
            Term::app(
                Term::app_icit(
                    Term::app(Term::Def(stuck_last), t.slow(0)),
                    t.quick(1),
                    Icit::Implicit,
                ),
                t.quick(2),
            ),
            v(0),
        ),
    );
    assert_eq!(
        read_back_args(&run(&t.p.g, &first)),
        [
            (None, Icit::Explicit),
            (Some(1), Icit::Implicit),
            (Some(2), Icit::Explicit),
            (Some(3), Icit::Explicit),
        ]
    );
    assert_eq!(
        read_back_args(&run(&t.p.g, &last)),
        [
            (Some(0), Icit::Explicit),
            (Some(1), Icit::Implicit),
            (Some(2), Icit::Explicit),
            (None, Icit::Explicit),
        ]
    );
}
