//! Trusted admission (`check::admit_trusted_*`): the check cache's trust
//! boundary (docs/proposals/check-cache.md, "As built (stage 3)", D1660).
//! What it installs must be exactly what checking installs, and what it
//! still refuses is only structural.

use crate::common::*;
use stitchwort_core::check::{self, DataDecl};
use stitchwort_core::globals::{Ctor, Kernel, State};
use stitchwort_core::hash::{data_hash, def_hash};
use stitchwort_core::{DefId, Limits, ProofMark, Sort, Term};

fn code<T>(result: Result<T, stitchwort_syntax::Diagnostic>) -> &'static str {
    result.err().map_or("ok", |d| d.code)
}

/// `a` again, every declaration admitted trusted with the terms checking
/// gave back, in the same order, as a cache replay does. For environments
/// whose groups each have one member, defined right after being declared.
fn trusted_copy(a: &Kernel) -> Kernel {
    let mut b = Kernel::default();
    let _operation = b.machine.budget.start(Limits::default());
    let (mut i, mut j) = (0, 0);
    while i < a.env.defs().len() || j < a.env.datas().len() {
        if j < a.env.datas().len() && a.env.datas()[j].defs_before() == i {
            let data = &a.env.datas()[j];
            assert_eq!(data.group().len(), 1);
            let decl = DataDecl {
                name: data.name().clone(),
                path: data.name().clone().clone(),
                span: data.span(),
                record: data.record(),
                indices: data.indices().to_vec(),
            };
            let ids = check::admit_trusted_data_decls(
                &mut b,
                data.params().to_vec(),
                data.sort(),
                vec![decl],
            )
            .expect("declared");
            let ctors = data
                .ctors()
                .iter()
                .map(|c| Ctor {
                    name: c.name.clone(),
                    fields: c.fields.clone(),
                    field_sorts: c.field_sorts.clone(),
                    field_erased: c.field_erased.clone(),
                    result: c.result.clone(),
                    implicit: c.implicit.clone(),
                    braced: c.braced,
                })
                .collect();
            check::admit_trusted_data_group(&mut b, vec![(ids[0], ctors)], true).expect("defined");
            j += 1;
        } else {
            let def = &a.env.defs()[i];
            assert_eq!(def.group().as_ref().map(|g| g.len()), Some(1));
            let id = check::admit_trusted_def(
                &mut b,
                def.name(),
                def.path(),
                def.ty(),
                def.theorem(),
                def.span(),
            )
            .expect("declared");
            assert_eq!(id, DefId(i));
            if def.fold() {
                check::mark_folded(&mut b, id);
            }
            if def.instance() {
                check::mark_instance(&mut b, id);
            }
            if def.opaque() {
                check::mark_opaque(&mut b, id);
            }
            check::set_unfolding(&mut b, id, def.unfolding());
            let body = (**def.body().expect("final")).clone();
            check::admit_trusted_group(&mut b, &[(id, body)]).expect("defined");
            if let Some(run) = def.own_run_body() {
                check::admit_trusted_run_body(&mut b, id, run).expect("run body");
            }
            i += 1;
        }
    }
    b
}

/// `double n = case n of Zero -> Zero; Succ m -> Succ (Succ (double m))`.
fn with_double(p: &mut Prelude) -> DefId {
    let nat = p.nat;
    let ty = arrow(p.nat_ty(), p.nat_ty());
    let double = declare(&mut p.g, "double", ty);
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
    check::define_def(&mut p.g, double, &body).expect("double");
    double
}

#[test]
fn a_trusted_copy_is_the_checked_environment() {
    let mut p = Prelude::new();
    with_double(&mut p);
    let a = &p.g;
    let b = trusted_copy(a);
    assert_eq!(a.env.defs().len(), b.env.defs().len());
    assert_eq!(a.env.datas().len(), b.env.datas().len());
    for (x, y) in a.env.defs().iter().zip(b.env.defs()) {
        assert_eq!(y.state(), State::Final);
        assert_eq!(x.arity(), y.arity(), "{}", x.name());
        assert_eq!(x.group(), y.group(), "{}", x.name());
        assert_eq!(x.path(), y.path());
        assert_eq!(format!("{:?}", x.body()), format!("{:?}", y.body()));
        assert_eq!(
            x.admitted_metadata(),
            y.admitted_metadata(),
            "{}: transparency set, lift_leaf, bare_lift_leaf, recursive",
            x.name()
        );
    }
    for (x, y) in a.env.datas().iter().zip(b.env.datas()) {
        assert_eq!(y.state(), State::Final);
        assert_eq!(x.group(), y.group());
        assert_eq!(
            (x.defs_before(), x.datas_before()),
            (y.defs_before(), y.datas_before())
        );
        assert_eq!(x.nestable(), y.nestable(), "{}", x.name());
        for (c, d) in x.ctors().iter().zip(y.ctors()) {
            assert_eq!(format!("{:?}", c.fields), format!("{:?}", d.fields));
            assert_eq!(c.field_sorts, d.field_sorts);
            assert_eq!(c.field_erased, d.field_erased);
            assert_eq!(c.implicit, d.implicit);
        }
    }
    for i in 0..a.env.defs().len() {
        let id = DefId(i);
        assert_eq!(
            def_hash(&a.ev(), id).unwrap(),
            def_hash(&b.ev(), id).unwrap()
        );
    }
    for i in 0..a.env.datas().len() {
        let id = stitchwort_core::DataId(i);
        assert_eq!(
            data_hash(&a.ev(), id).unwrap(),
            data_hash(&b.ev(), id).unwrap()
        );
    }
}

/// The point of trusting: a body checking would refuse (it doesn't
/// terminate) is installed as given. This is why a cache entry is part of
/// the trusted base, and why `--no-cache` is the full check. The trusted
/// terms carry the proof marks checking would have given them (`n` is a
/// number), as a cache entry's do: trusted admission takes marks as given,
/// and under the reference feature checks them (`reference::validate_marks`).
#[test]
fn trusted_admission_does_not_check() {
    let mut p = Prelude::new();
    let ty = arrow(p.nat_ty(), p.nat_ty());
    let looping = |f| lam("n", app(Term::Def(f), [v(0)]));
    let checked = declare(&mut p.g, "loop", ty.clone());
    assert_ne!(
        code(check::define_def(&mut p.g, checked, &looping(checked))),
        "ok"
    );
    let not_proof = |t: Term| match &t {
        Term::Pi(x, i, a, b, _) => {
            Term::Pi(x.clone(), *i, a.clone(), b.clone(), ProofMark::NotProof)
        }
        Term::Lam(x, i, b, _) => Term::Lam(x.clone(), *i, b.clone(), ProofMark::NotProof),
        _ => t,
    };
    let trusted = check::admit_trusted_def(
        &mut p.g,
        &"loop2".into(),
        &"loop2".into(),
        &not_proof(ty),
        false,
        span(),
    )
    .unwrap();
    check::admit_trusted_group(&mut p.g, &[(trusted, not_proof(looping(trusted)))]).unwrap();
    assert_eq!(p.g.def(trusted).state(), State::Final);
}

#[test]
fn trusted_admission_still_refuses_what_isnt_there() {
    let mut p = Prelude::new();
    let ty = arrow(p.nat_ty(), p.nat_ty());
    // A body naming another pending definition.
    let pending = declare(&mut p.g, "pending", ty.clone());
    let f =
        check::admit_trusted_def(&mut p.g, &"f".into(), &"f".into(), &ty, false, span()).unwrap();
    let calls = lam("n", app(Term::Def(pending), [v(0)]));
    assert_eq!(
        code(check::admit_trusted_group(&mut p.g, &[(f, calls)])),
        "E-MALFORMED"
    );
    assert_eq!(p.g.def(f).state(), State::Pending);
    // A type naming a definition that doesn't exist.
    let unknown = arrow(p.nat_ty(), app(Term::Def(DefId(9999)), []));
    assert_eq!(
        code(check::admit_trusted_def(
            &mut p.g,
            &"g".into(),
            &"g".into(),
            &unknown,
            false,
            span()
        )),
        "E-MALFORMED"
    );
    // A group already defined.
    let add = p.add;
    let body = (**p.g.def(add).body().unwrap()).clone();
    assert_eq!(
        code(check::admit_trusted_group(&mut p.g, &[(add, body)])),
        "E-MALFORMED"
    );
}

/// A refused trusted group leaves its members as they were, so the cache
/// replay that tried it can elaborate them on a kernel it didn't change:
/// a statement declared before the replay stays pending, and checking its
/// proof then succeeds as it would have without the replay (SW-6416).
#[test]
fn a_refused_trusted_group_leaves_its_statements_pending() {
    let mut p = Prelude::new();
    let ty = arrow(p.nat_ty(), p.nat_ty());
    let pending = declare(&mut p.g, "pending", ty.clone());
    let f = declare(&mut p.g, "f", ty.clone());
    let g = declare(&mut p.g, "g", ty);
    let calls = lam("n", app(Term::Def(pending), [v(0)]));
    let identity = lam("n", v(0));
    assert_eq!(
        code(check::admit_trusted_group(
            &mut p.g,
            &[(f, identity.clone()), (g, calls)]
        )),
        "E-MALFORMED"
    );
    for id in [f, g] {
        let def = p.g.def(id);
        assert_eq!(def.state(), State::Pending);
        assert_eq!(def.arity(), 0);
        assert!(def.group().is_none());
    }
    check::define_group(&mut p.g, &[(f, identity.clone())]).expect("defined");
    assert_eq!(p.g.def(f).state(), State::Final);
    check::define_group(&mut p.g, &[(g, identity)]).expect("defined");
    assert_eq!(p.g.def(g).state(), State::Final);
}

#[test]
fn a_trusted_constructor_of_the_wrong_shape_is_refused() {
    let mut p = Prelude::new();
    let ids = check::admit_trusted_data_decls(
        &mut p.g,
        vec![],
        Sort::Type(0),
        vec![DataDecl {
            name: "Box".into(),
            path: "Box".into(),
            span: span(),
            record: false,
            indices: vec![],
        }],
    )
    .unwrap();
    // One field, but no sort or erasure flag for it.
    let ctor = Ctor {
        name: "MkBox".into(),
        fields: vec![("n".into(), p.nat_ty())],
        field_sorts: vec![],
        field_erased: vec![],
        result: vec![],
        implicit: vec![false],
        braced: false,
    };
    assert_eq!(
        code(check::admit_trusted_data_group(
            &mut p.g,
            vec![(ids[0], vec![ctor])],
            false
        )),
        "E-MALFORMED"
    );
    assert_eq!(p.g.data(ids[0]).state(), State::Failed);
}

/// A constructor of the right shape whose field is recorded as a proof
/// (`Prop`, erased) though it is a `Nat`: trusted admission takes it, and
/// working the sorts out again refuses it.
#[test]
fn recomputing_field_sorts_refuses_a_wrong_recorded_sort() {
    let admit = |recompute| {
        let mut p = Prelude::new();
        let ids = check::admit_trusted_data_decls(
            &mut p.g,
            vec![],
            Sort::Type(0),
            vec![DataDecl {
                name: "Box".into(),
                path: "Box".into(),
                span: span(),
                record: false,
                indices: vec![],
            }],
        )
        .unwrap();
        let ctor = Ctor {
            name: "MkBox".into(),
            fields: vec![("n".into(), p.nat_ty())],
            field_sorts: vec![Sort::Prop],
            field_erased: vec![true],
            result: vec![],
            implicit: vec![false],
            braced: false,
        };
        check::admit_trusted_data_group(&mut p.g, vec![(ids[0], vec![ctor])], recompute)
            .map_err(|d| d.code)
    };
    assert!(admit(false).is_ok());
    assert_eq!(admit(true), Err("E-MALFORMED"));
}

/// SW-1886: working out which parameters are proofs runs out of steps: the
/// admission fails, rather than recording that none is a proof.
#[test]
fn running_out_of_steps_on_proof_params_fails_the_admission() {
    let mut p = Prelude::new();
    let decl = || DataDecl {
        name: "Box".into(),
        path: "Box".into(),
        span: span(),
        record: false,
        indices: vec![],
    };
    let params = vec![(
        "h".into(),
        eq(Some(p.nat_ty()), p.plus(p.num(30), p.num(30)), p.num(60)),
    )];
    let ids = {
        let saved = p.g.machine.budget.start(Limits::default());
        let ids =
            check::admit_trusted_data_decls(&mut p.g, params.clone(), Sort::Type(0), vec![decl()]);
        p.g.machine.budget.restore(saved);
        ids
    };
    assert_eq!(p.g.data(ids.unwrap()[0]).proof_params(), [true]);
    let tiny = Limits {
        work: 1,
        ..Limits::default()
    };
    let saved = p.g.machine.budget.start(tiny);
    let r = check::admit_trusted_data_decls(&mut p.g, params, Sort::Type(0), vec![decl()]);
    p.g.machine.budget.restore(saved);
    assert_eq!(code(r), "E-RESOURCE");
}

/// SW-1886: an attempt that ran out of time is the operation's too, however
/// the caller ends it.
#[test]
fn restore_attempt_passes_a_deadline_on() {
    let b = stitchwort_core::budget::Budget::default();
    b.set_deadline(Some(std::time::Instant::now()));
    let _op = b.operation(Limits::default());
    let saved = b.start_attempt(Limits::default());
    for _ in 0..100_000 {
        if b.exhausted().is_some() {
            break;
        }
        let _ = b.step();
    }
    assert!(b.restore_attempt(saved));
    assert_eq!(
        b.exhausted(),
        Some(stitchwort_core::budget::ResourceError::Deadline)
    );
}

/// SW-7038: a dropped attempt passes a passed deadline on too, so a caller
/// that takes the attempt's failure as "no" can't turn the deadline into one.
#[test]
fn dropped_attempt_passes_a_deadline_on() {
    let b = stitchwort_core::budget::Budget::default();
    b.set_deadline(Some(std::time::Instant::now()));
    let _op = b.operation(Limits::default());
    {
        let _attempt = b.attempt(Limits::default());
        for _ in 0..100_000 {
            if b.exhausted().is_some() {
                break;
            }
            let _ = b.step();
        }
        assert!(b.exhausted().is_some());
    }
    assert_eq!(
        b.exhausted(),
        Some(stitchwort_core::budget::ResourceError::Deadline)
    );
}

/// SW-1886: an attempt that runs out of steps is the attempt's "no", not
/// the operation's: nothing is passed on.
#[test]
fn restore_attempt_keeps_running_out_of_steps_to_the_attempt() {
    let b = stitchwort_core::budget::Budget::default();
    let _op = b.operation(Limits::default());
    let saved = b.start_attempt(Limits {
        work: 1,
        ..Limits::default()
    });
    assert!((0..10).any(|_| b.step().is_err()));
    assert!(!b.restore_attempt(saved));
    assert_eq!(b.exhausted(), None);
    assert_eq!(b.step(), Ok(()));
}
