//! Refining a context (`check::substitute`, `check::reread`) builds most
//! nodes directly rather than reading each value back and evaluating it
//! again (SW-2481). These pin that to what the readback and evaluation make.

use crate::common::*;
use stitchwort_core::check::{
    refine_in, reread, reread_in, reread_kept, substitute, substitute_in,
};
use stitchwort_core::value::{
    Head, Spine, Value, apply, apply_icit, eval, quote, quote_as_written, quote_as_written_or,
    quote_folded,
};
use stitchwort_core::{DefId, Ev, Icit, Kernel, Limits, ResourceError, Term};

const LEVEL: usize = 4;
/// The variable substituted for, at level 1: de Bruijn index 2 at `LEVEL`.
const X: usize = 1;

fn at(level: usize) -> Term {
    v(LEVEL - 1 - level)
}

/// `double n = n + n`, written as recursion so it isn't a native.
fn define_double(p: &mut Prelude) -> DefId {
    let nat = p.nat;
    let nat_ty = p.nat_ty();
    let double = declare(&mut p.g, "double", arrow(nat_ty.clone(), nat_ty));
    let body = lam(
        "n",
        case(
            0,
            nat,
            vec![
                (vec![], Term::Ctor(nat, 0, vec![])),
                (
                    vec!["m"],
                    Term::ctor(
                        nat,
                        1,
                        vec![Term::ctor(nat, 1, vec![app(Term::Def(double), [v(0)])])],
                    ),
                ),
            ],
        ),
    );
    stitchwort_core::check::define_def(&mut p.g, double, &body).expect("double");
    double
}

/// `f` (the variable at level 0) applied to the one before twice, `depth`
/// times, from the variable at `X`: each level's spine holds the last
/// value twice, so the value is a chain of shared spines.
fn shared_spines(g: &Kernel, depth: usize) -> Value {
    let f = Value::var(0);
    let mut t = Value::var(X);
    for _ in 0..depth {
        let once = apply(&g.ev(), f.clone(), t.clone()).unwrap();
        t = apply(&g.ev(), once, t).unwrap();
    }
    t
}

/// The terms the values are made from, at `LEVEL`.
fn terms(p: &Prelude) -> Vec<Term> {
    let nat_ty = p.nat_ty();
    vec![
        at(X),
        at(2),
        p.succ(p.succ(at(X))),
        Term::ctor(p.list, 1, vec![at(X), Term::ctor(p.list, 0, vec![])]),
        eq(Some(nat_ty.clone()), p.plus(at(X), at(2)), p.succ(at(3))),
        Term::data(p.list, vec![nat_ty]),
        app(at(0), [at(X), p.succ(at(X))]),
    ]
}

/// What substituting `value` for `X` should give for `v`: its readback
/// evaluated again, with `X` standing for `value`.
fn expected(g: &Kernel, value: &Value, v: &Value) -> Value {
    let mut env: Vec<Value> = (0..LEVEL).map(Value::var).collect();
    env[X] = value.clone();
    eval(&g.ev(), &env, &quote_folded(&g.ev(), LEVEL, v).unwrap()).unwrap()
}

#[test]
fn substitution_builds_what_readback_and_evaluation_make() {
    let p = Prelude::new();
    let g = &p.g;
    let identity: Vec<Value> = (0..LEVEL).map(Value::var).collect();
    let mut values: Vec<Value> = terms(&p)
        .iter()
        .map(|t| eval(&g.ev(), &identity, t).unwrap())
        .collect();
    values.push(shared_spines(g, 6));
    // `X` as a constructor around a variable, and as a number, which makes
    // `Succ (Succ X)` a number too.
    let succ = eval(&g.ev(), &identity, &p.succ(at(3))).unwrap();
    let zero = eval(&g.ev(), &identity, &p.num(0)).unwrap();
    for value in [succ, zero] {
        let got = substitute(&g.ev(), LEVEL, X, &value, &values).unwrap();
        for (v, got) in values.iter().zip(&got) {
            // Node for node: the same structure, numbers and `Apart` facts.
            assert_eq!(
                format!("{got:?}"),
                format!("{:?}", expected(g, &value, v)),
                "substituting {value:?} in {v:?}"
            );
        }
    }
}

#[test]
fn rereading_builds_what_readback_and_evaluation_make() {
    let p = Prelude::new();
    let g = &p.g;
    let identity: Vec<Value> = (0..LEVEL).map(Value::var).collect();
    let mut values: Vec<Value> = terms(&p)
        .iter()
        .map(|t| eval(&g.ev(), &identity, t).unwrap())
        .collect();
    values.push(shared_spines(g, 6));
    let got = reread(&g.ev(), LEVEL, &values).unwrap();
    for (v, got) in values.iter().zip(&got) {
        let want = eval(&g.ev(), &identity, &quote(&g.ev(), LEVEL, v).unwrap()).unwrap();
        assert_eq!(format!("{got:?}"), format!("{want:?}"), "rereading {v:?}");
    }
}

#[test]
fn substitution_keeps_glued_calls_that_dont_change() {
    let mut p = Prelude::new();
    let double = define_double(&mut p);
    let g = &p.g;
    let identity: Vec<Value> = (0..LEVEL).map(Value::var).collect();
    g.machine.glue.set(true);
    // A call stuck on `X`, one on another variable, and one that steps at
    // once, alone and inside a value that changes.
    let stuck = app(Term::Def(double), [at(X)]);
    let other = app(Term::Def(double), [at(2)]);
    let at_once = app(Term::Def(double), [p.num(3)]);
    let terms = [
        stuck.clone(),
        other.clone(),
        at_once.clone(),
        eq(Some(p.nat_ty()), at_once, at(X)),
        eq(Some(p.nat_ty()), other, stuck),
    ];
    let values: Vec<Value> = terms
        .iter()
        .map(|t| eval(&g.ev(), &identity, t).unwrap())
        .collect();
    let value = eval(&g.ev(), &identity, &p.succ(at(3))).unwrap();
    let got = substitute(&g.ev(), LEVEL, X, &value, &values).unwrap();
    assert!(matches!(&got[1], Value::Call(id, ..) if *id == double));
    assert!(
        matches!(&got[2], Value::Call(id, ..) if *id == double),
        "kept"
    );
    for (v, got) in values.iter().zip(&got) {
        // The same term read back folded: a kept call that steps at once
        // is forced by the readback.
        assert_eq!(
            format!("{:?}", quote_folded(&g.ev(), LEVEL, got).unwrap()),
            format!(
                "{:?}",
                quote_folded(&g.ev(), LEVEL, &expected(g, &value, v)).unwrap()
            ),
            "substituting in {v:?}"
        );
    }
    g.machine.glue.set(false);
}

/// A case's goal is made again for each branch (`reread_in`), and that
/// keeps a call that steps at once as the call, as substitution does:
/// forcing it computed a huge number in a goal that never looks at it
/// (SW-7437).
#[test]
fn rereading_a_goal_keeps_glued_calls_that_step_at_once() {
    let mut p = Prelude::new();
    let double = define_double(&mut p);
    let g = &p.g;
    let identity: Vec<Value> = (0..LEVEL).map(Value::var).collect();
    g.machine.glue.set(true);
    let at_once = app(Term::Def(double), [p.num(3)]);
    let values: Vec<Value> = [at_once.clone(), eq(Some(p.nat_ty()), at_once, at(X))]
        .iter()
        .map(|t| eval(&g.ev(), &identity, t).unwrap())
        .collect();
    let got = reread_in(&g.ev(), &identity, &values).unwrap();
    assert!(
        matches!(&got[0], Value::Call(id, ..) if *id == double),
        "kept as the call"
    );
    g.machine.glue.set(false);
}

/// Function types are read back and evaluated again whole. The closures
/// that makes hold one environment between them, not a copy of the context
/// each: a `case` of n branches under n function-typed hypotheses re-reads
/// n² of them.
#[test]
fn reread_function_types_share_one_environment() {
    let p = Prelude::new();
    let g = &p.g;
    let identity: Vec<Value> = (0..LEVEL).map(Value::var).collect();
    // `X` under the one binder.
    let x = v(LEVEL - X);
    let terms = [
        pi("n", p.nat_ty(), eq(Some(p.nat_ty()), v(0), x.clone())),
        pi("m", p.nat_ty(), eq(Some(p.nat_ty()), p.succ(v(0)), x)),
    ];
    let values: Vec<Value> = terms
        .iter()
        .map(|t| eval(&g.ev(), &identity, t).unwrap())
        .collect();
    let value = eval(&g.ev(), &identity, &p.succ(at(3))).unwrap();
    let substituted = substitute(&g.ev(), LEVEL, X, &value, &values).unwrap();
    let reread = reread(&g.ev(), LEVEL, &values).unwrap();
    for (what, got) in [("substituted", substituted), ("reread", reread)] {
        let [Value::Pi(_, _, _, first, _), Value::Pi(_, _, _, second, _)] = &got[..] else {
            panic!("{what}: two function types, not {got:?}");
        };
        assert!(first.env.ptr_eq(&second.env), "{what}");
    }
}

#[test]
fn shared_spines_are_substituted_into_once() {
    let p = Prelude::new();
    let g = &p.g;
    // Walked as a tree, 2^40 nodes; as stored, 40 spines.
    let deep = shared_spines(g, 40);
    let value = eval(
        &g.ev(),
        &(0..LEVEL).map(Value::var).collect::<Vec<_>>(),
        &p.succ(at(3)),
    )
    .unwrap();
    let saved = g.machine.budget.start(Limits {
        work: 10_000,
        ..Limits::default()
    });
    let got = substitute(&g.ev(), LEVEL, X, &value, std::slice::from_ref(&deep));
    let reread_too = reread(&g.ev(), LEVEL, std::slice::from_ref(&deep));
    g.machine.budget.restore(saved);
    assert!(got.is_ok(), "within 10,000 steps");
    assert!(reread_too.is_ok(), "within 10,000 steps");
}

/// One metavariable, `?0`, with the solution the test gives it.
struct One(std::cell::RefCell<Option<Value>>);

impl stitchwort_core::Metas for One {
    fn solution(&self, _m: usize) -> Option<Value> {
        self.0.borrow().clone()
    }
    fn epoch(&self) -> u64 {
        1
    }
    fn solved(&self) -> u64 {
        0
    }
}

/// `?0` unsolved, and `?1` with the solution the test gives it.
struct ZeroAndOne(std::cell::RefCell<Option<Value>>);

impl stitchwort_core::Metas for ZeroAndOne {
    fn solution(&self, m: usize) -> Option<Value> {
        match m {
            0 => None,
            1 => self.0.borrow().clone(),
            _ => None,
        }
    }
    fn epoch(&self) -> u64 {
        1
    }
    fn solved(&self) -> u64 {
        0
    }
}

/// `?0` applied to the one before twice, `depth` times, from the variable
/// at level 0: an unfinished `match`'s call, which takes every `let`
/// before it, each the same kind of call (SW-7351).
fn shared_unknowns(g: &Ev, depth: usize) -> Value {
    let mut t = Value::var(0);
    for _ in 0..depth {
        let unknown = Value::Neutral(Head::Meta(0), Spine::new());
        let once = apply(g, unknown, t.clone()).unwrap();
        t = apply(g, once, t).unwrap();
    }
    t
}

/// A case split keeps a variable whose value is an unsolved unknown's
/// call on variables it doesn't touch, as it is, rather than writing it
/// out as a tree (2^40 nodes here) and evaluating it again (SW-7364). A
/// solved one is still substituted into: its readback is the solution.
#[test]
fn refinement_keeps_unsolved_unknowns_calls() {
    let p = Prelude::new();
    let metas = One(std::cell::RefCell::new(None));
    let g = Ev {
        metas: &metas,
        ..p.g.ev()
    };
    let identity: Vec<Value> = (0..LEVEL).map(Value::var).collect();
    let mut env = identity.clone();
    env[2] = shared_unknowns(&g, 40);
    let nat = eval(&g, &[], &p.nat_ty()).unwrap();
    let types = vec![nat.clone(); LEVEL];
    let zero = eval(&g, &identity, &p.num(0)).unwrap();
    let saved = p.g.machine.budget.start(Limits {
        work: 10_000,
        ..Limits::default()
    });
    let refined = refine_in(&g, &env, &types, 3, &zero, &nat, |_| false);
    p.g.machine.budget.restore(saved);
    let refined = refined.expect("within 10,000 steps");
    assert!(refined.unchanged[2], "kept as it was");

    // Split on the variable the calls are applied to: rebuilt, sharing
    // what it shared, as reading back and evaluating would make it.
    let saved = p.g.machine.budget.start(Limits {
        work: 10_000,
        ..Limits::default()
    });
    let refined = refine_in(&g, &env, &types, 0, &zero, &nat, |_| false);
    p.g.machine.budget.restore(saved);
    let refined = refined.expect("within 10,000 steps");
    assert!(!refined.unchanged[2], "it mentions the split variable");
    let small = shared_unknowns(&g, 4);
    env[2] = small.clone();
    let refined = refine_in(&g, &env, &types, 0, &zero, &nat, |_| false).unwrap();
    let mut rho = identity.clone();
    rho[0] = zero.clone();
    let want = eval(&g, &rho, &quote_folded(&g, LEVEL, &small).unwrap()).unwrap();
    assert_eq!(format!("{:?}", refined.env[2]), format!("{want:?}"));

    // Solved, `?0` reads back as its solution, so the value is rebuilt.
    *metas.0.borrow_mut() = Some(Value::var(1));
    env[2] = shared_unknowns(&g, 2);
    let refined = refine_in(&g, &env, &types, 3, &zero, &nat, |_| false).unwrap();
    assert!(
        !refined.unchanged[2],
        "a solved unknown is substituted into"
    );
}

/// An unsolved unknown's implicit application keeps its implicitness when
/// refined, so a dropped `Icit::Implicit` would show.
#[test]
fn refinement_keeps_unknowns_implicit_application() {
    let p = Prelude::new();
    let metas = One(std::cell::RefCell::new(None));
    let g = Ev {
        metas: &metas,
        ..p.g.ev()
    };
    let identity: Vec<Value> = (0..LEVEL).map(Value::var).collect();
    let mut env = identity.clone();
    env[2] = apply_icit(
        &g,
        Value::Neutral(Head::Meta(0), Spine::new()),
        Value::var(0),
        Icit::Implicit,
    )
    .unwrap();
    let nat = eval(&g, &[], &p.nat_ty()).unwrap();
    let types = vec![nat.clone(); LEVEL];
    let refined = refine_in(&g, &env, &types, 0, &Value::var(2), &nat, |_| false).unwrap();
    let got = quote_folded(&g, LEVEL, &refined.env[2]).unwrap();
    let want = Term::app_icit(Term::Meta(0), at(2), Icit::Implicit);
    assert_eq!(format!("{got:?}"), format!("{want:?}"));
}

/// `reread` and `reread_in` both rebuild an unsolved unknown's application
/// head for head, the latter in its environment.
#[test]
fn rereading_keeps_unknowns_application() {
    let p = Prelude::new();
    let metas = One(std::cell::RefCell::new(None));
    let g = Ev {
        metas: &metas,
        ..p.g.ev()
    };
    let value = apply(
        &g,
        Value::Neutral(Head::Meta(0), Spine::new()),
        Value::var(0),
    )
    .unwrap();
    let got = reread(&g, LEVEL, std::slice::from_ref(&value)).unwrap();
    let term = quote(&g, LEVEL, &got[0]).unwrap();
    let want = Term::app(Term::Meta(0), at(0));
    assert_eq!(format!("{term:?}"), format!("{want:?}"), "reread");
    let mut env: Vec<Value> = (0..LEVEL).map(Value::var).collect();
    env[0] = Value::var(2);
    let got = reread_in(&g, &env, std::slice::from_ref(&value)).unwrap();
    let term = quote_folded(&g, LEVEL, &got[0]).unwrap();
    let want = Term::app(Term::Meta(0), at(2));
    assert_eq!(format!("{term:?}"), format!("{want:?}"), "reread_in");
}

/// An unsolved unknown applied to a solved one: refining puts the argument
/// back as the solution.
#[test]
fn refinement_solves_an_unknown_argument_of_an_unsolved_unknown() {
    let p = Prelude::new();
    let metas = ZeroAndOne(std::cell::RefCell::new(Some(Value::var(1))));
    let g = Ev {
        metas: &metas,
        ..p.g.ev()
    };
    let value = apply(
        &g,
        Value::Neutral(Head::Meta(0), Spine::new()),
        Value::Neutral(Head::Meta(1), Spine::new()),
    )
    .unwrap();
    let identity: Vec<Value> = (0..LEVEL).map(Value::var).collect();
    let mut env = identity.clone();
    env[2] = value;
    let nat = eval(&g, &[], &p.nat_ty()).unwrap();
    let types = vec![nat.clone(); LEVEL];
    let refined = refine_in(&g, &env, &types, 0, &Value::var(2), &nat, |_| false).unwrap();
    let got = quote_folded(&g, LEVEL, &refined.env[2]).unwrap();
    let want = Term::app(Term::Meta(0), at(1));
    assert_eq!(format!("{got:?}"), format!("{want:?}"));
}

/// A read-back of a value whose parts are shared (2^40 nodes as a tree,
/// 40 spines as stored) that is bound to run out of steps ends at once,
/// with the error, steps and notes that reading it to the end of its steps
/// gives; where a limit on nodes might come first, it is read as before
/// (SW-7365).
#[test]
fn foreseen_read_back_running_out_ends_as_reading_would() {
    let p = Prelude::new();
    let metas = One(std::cell::RefCell::new(None));
    let g = Ev {
        metas: &metas,
        ..p.g.ev()
    };
    let deep = shared_unknowns(&g, 40);
    let read = |limits: Limits, foresight: bool| {
        stitchwort_core::value::set_foresight_off(!foresight);
        let before = stitchwort_core::value::foresight_ended();
        let total = p.g.machine.budget.total_work();
        let saved = p.g.machine.budget.start(limits);
        let result = quote_as_written(&g, LEVEL, &deep).map(|_| ());
        let work = p.g.machine.budget.total_work() - total;
        let left = p.g.machine.budget.work_left();
        let large = p.g.machine.budget.take_too_large();
        p.g.machine.budget.restore(saved);
        let ended = stitchwort_core::value::foresight_ended() - before;
        stitchwort_core::value::set_foresight_off(false);
        (result, work, left, large, ended)
    };
    // Fewer steps than nodes allowed, then more.
    for (work, foreseen) in [(6_000, 1), (100_000, 0)] {
        let limits = Limits {
            work,
            size: 10_000,
            ..Limits::default()
        };
        let (with, without) = (read(limits, true), read(limits, false));
        assert!(with.0.is_err(), "runs into its limit");
        assert_eq!(with.4, foreseen, "foreseen or not");
        assert_eq!(without.4, 0, "not foreseen when turned off");
        assert_eq!(
            (&with.0, with.1, with.2, with.3),
            (&without.0, without.1, without.2, without.3),
            "the same end, steps and notes"
        );
    }
}

/// `ignore 0 t = 0`, `ignore (Succ _) t = 1`: a call that steps at once and
/// drops `t`.
fn define_ignore(p: &mut Prelude) -> DefId {
    let nat = p.nat;
    let nat_ty = p.nat_ty();
    let ty = arrow(nat_ty.clone(), arrow(nat_ty.clone(), nat_ty));
    let ignore = declare(&mut p.g, "ignore", ty);
    let arms = vec![(vec![], p.num(0)), (vec!["m"], p.num(1))];
    let body = lam("n", lam("t", case(1, nat, arms)));
    stitchwort_core::check::define_def(&mut p.g, ignore, &body).expect("ignore");
    ignore
}

/// Values holding `ignore 0 t`, where `t` is 40 spines as stored and 2^40
/// nodes as a term: the call itself, one in an equation, and one in a
/// function type, whose closure is read back whole.
fn calls_dropping_a_huge_argument(p: &Prelude, ignore: DefId) -> Vec<Value> {
    let g = &p.g;
    let mut env: Vec<Value> = (0..LEVEL).map(Value::var).collect();
    env[2] = shared_spines(g, 40);
    let call = |t: Term| app(Term::Def(ignore), [p.num(0), t]);
    let nat = || Some(p.nat_ty());
    [
        call(at(2)),
        eq(nat(), call(at(2)), at(X)),
        pi("u", p.nat_ty(), eq(nat(), call(v(LEVEL - 2)), v(0))),
    ]
    .iter()
    .map(|t| eval(&g.ev(), &env, t).unwrap())
    .collect()
}

/// A call too large to write out, for an argument it drops, is computed
/// instead when the kernel refines a context, and when the elaborator reads
/// one again for a case on an indexed family (SW-7455).
#[test]
fn a_call_too_large_to_write_out_is_read_back_computed() {
    let mut p = Prelude::new();
    let ignore = define_ignore(&mut p);
    let g = &p.g;
    g.machine.glue.set(true);
    let values = calls_dropping_a_huge_argument(&p, ignore);
    let identity: Vec<Value> = (0..LEVEL).map(Value::var).collect();
    let succ = eval(&g.ev(), &identity, &p.succ(at(3))).unwrap();
    let saved = g.machine.budget.start(Limits {
        size: 10_000,
        ..Limits::default()
    });
    let ev = g.ev();
    for v in &values {
        let written = quote_as_written(&ev, LEVEL, v);
        assert!(matches!(written, Err(ResourceError::Size(10_000))));
    }
    g.machine.budget.take_too_large();
    let refined = refine_in(&ev, &identity, &values, X, &succ, &values[2], |_| false);
    let mut refined = refined.unwrap();
    refined.types.push(refined.goal);
    let results = [
        (
            "substitute",
            &succ,
            substitute(&ev, LEVEL, X, &succ, &values),
        ),
        (
            "substitute_in",
            &succ,
            substitute_in(&ev, &identity, X, &succ, &values),
        ),
        ("refine_in", &succ, Ok(refined.types)),
        (
            "reread_in",
            &identity[X],
            reread_in(&ev, &identity, &values),
        ),
        (
            "reread_kept",
            &identity[X],
            reread_kept(&ev, LEVEL, &values),
        ),
    ];
    for (what, value, got) in results {
        let got = got.unwrap_or_else(|e| panic!("{what}: {e}"));
        for (v, got) in values.iter().zip(&got) {
            assert_eq!(
                format!("{:?}", quote_folded(&ev, LEVEL, got).unwrap()),
                format!(
                    "{:?}",
                    quote_folded(&ev, LEVEL, &expected(g, value, v)).unwrap()
                ),
                "{what}"
            );
        }
    }
    assert_eq!(g.machine.budget.take_too_large(), None, "no note is left");
    g.machine.budget.restore(saved);
    g.machine.glue.set(false);
}

/// Only a term too large or too costly makes `quote_as_written_or` try its other
/// read-back: an operation out of steps, or cancelled, has ended.
#[test]
fn only_a_term_too_large_is_read_back_another_way() {
    let p = Prelude::new();
    let g = p.g.ev();
    let budget = &p.g.machine.budget;
    let deep = shared_spines(&p.g, 40);
    let read = |limits: Limits| {
        let saved = budget.start(limits);
        let mut tried = false;
        let read = quote_as_written_or(&g, LEVEL, &deep, || {
            tried = true;
            Ok(Some(Term::Refl))
        });
        budget.restore(saved);
        (read.map(|_| ()), tried)
    };
    let small = Limits {
        size: 10_000,
        ..Limits::default()
    };
    assert_eq!(read(small), (Ok(()), true));
    // Out of steps in the middle, and foreseen to be.
    for size in [Limits::default().size, 10_000] {
        let limits = Limits {
            work: 6_000,
            size,
            ..Limits::default()
        };
        assert_eq!(read(limits), (Err(ResourceError::Work), false));
    }
    let flag = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(true));
    budget.set_cancel_flag(flag);
    budget.watch_cancel(true);
    assert_eq!(
        read(Limits::default()),
        (Err(ResourceError::Cancelled), false)
    );
}
