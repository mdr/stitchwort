//! Content hashes distinguish everything that matters about a declaration.

use std::rc::Rc;
use stitchwort_core::ProofMark;

use crate::common::*;
use stitchwort_core::check;
use stitchwort_core::globals::{Assumption, HashKey};
use stitchwort_core::hash::{
    ContentHash, Renaming, data_hash, def_hash, interface_hash, proofless_data_hash,
    proofless_hash, renamed_data_hash, renamed_def_hash, type_hash,
};
use stitchwort_core::partial::{self, Primitive};
use stitchwort_core::{DataId, DefId, Icit, Kernel, Limits, ResourceError, Sort, Term, registry};

/// Defines `name : ty = body` in a fresh prelude and returns its hash.
fn hash(
    ty: impl Fn(&Prelude) -> Term,
    body: impl Fn(&Prelude) -> Term,
    theorem: bool,
) -> ContentHash {
    let mut p = Prelude::new();
    let (ty, body) = (ty(&p), body(&p));
    let id = check::declare_def(
        &mut p.g,
        &"x".into(),
        &"x".into(),
        &ty,
        theorem,
        false,
        span(),
    )
    .expect("type checks");
    check::define_def(&mut p.g, id, &body).expect("body checks");
    def_hash(&p.g.ev(), id).unwrap().expect("defined")
}

#[test]
fn hashes_distinguish_every_part_of_a_definition() {
    let nat_id = |p: &Prelude| arrow(p.nat_ty(), p.nat_ty());
    let identity = |_: &Prelude| lam("n", v(0));
    let base = hash(nat_id, identity, false);
    assert_eq!(base, hash(nat_id, identity, false), "deterministic");

    // A different body, a different variable, a different literal.
    assert_ne!(
        base,
        hash(nat_id, |p| lam("n", p.plus(v(0), p.num(0))), false)
    );
    let two = hash(|p| p.nat_ty(), |p| p.num(2), false);
    assert_ne!(two, hash(|p| p.nat_ty(), |p| p.num(3), false));
    let first = hash(
        |p| arrow(p.nat_ty(), arrow(p.nat_ty(), p.nat_ty())),
        |_| lam("a", lam("b", v(1))),
        false,
    );
    let second = hash(
        |p| arrow(p.nat_ty(), arrow(p.nat_ty(), p.nat_ty())),
        |_| lam("a", lam("b", v(0))),
        false,
    );
    assert_ne!(first, second, "which variable");

    // Implicitness.
    let implicit = hash(
        |p| {
            Term::Pi(
                "n".into(),
                Icit::Implicit,
                Rc::new(p.nat_ty()),
                Rc::new(p.nat_ty()),
                ProofMark::Unknown,
            )
        },
        |_| ilam("n", v(0)),
        false,
    );
    assert_ne!(base, implicit);

    // Universe levels.
    let small = hash(|_| ty_n(1), |_| ty(), false);
    let large = hash(|_| ty_n(2), |_| ty_n(1), false);
    assert_ne!(small, large);
    let prop_type = hash(|_| ty(), |_| prop(), false);
    assert_ne!(small, prop_type);

    // Whether it's a theorem.
    let statement = |p: &Prelude| eq(None, p.num(1), p.num(1));
    assert_ne!(
        hash(statement, |_| Term::Refl, true),
        hash(statement, |_| Term::Refl, false)
    );
}

#[test]
fn hashes_distinguish_which_data_type_is_used() {
    let mut p = Prelude::new();
    // Two data types with identical structure but different names.
    let mut declare = |name: &str| {
        let d = data(&mut p.g, name, vec![], Sort::Type(0));
        check::define_ctors(&mut p.g, d, vec![ctor("Mk", vec![])]).expect("checks");
        d
    };
    let (a, b) = (declare("A"), declare("B"));
    assert_ne!(
        data_hash(&p.g.ev(), a).unwrap(),
        data_hash(&p.g.ev(), b).unwrap()
    );
    let mut identity_on = |d: DataId| {
        let ty = arrow(Term::Data(d, vec![]), Term::Data(d, vec![]));
        let id = check::declare_def(
            &mut p.g,
            &"f".into(),
            &"f".into(),
            &ty,
            false,
            false,
            span(),
        )
        .unwrap();
        check::define_def(&mut p.g, id, &lam("x", v(0))).unwrap();
        def_hash(&p.g.ev(), id).unwrap().unwrap()
    };
    assert_ne!(identity_on(a), identity_on(b));
}

#[test]
fn a_data_type_has_a_hash_only_once_its_constructors_are_defined() {
    let mut p = Prelude::new();
    let d = data(&mut p.g, "Later", vec![], Sort::Type(0));
    assert_eq!(data_hash(&p.g.ev(), d).unwrap(), None, "pending");
    check::define_ctors(&mut p.g, d, vec![ctor("One", vec![])]).unwrap();
    assert!(data_hash(&p.g.ev(), d).unwrap().is_some());
}

#[test]
fn hashes_print_as_short_hex() {
    let h = hash(|p| p.nat_ty(), |p| p.num(1), false);
    assert_eq!(h.hex().len(), 64);
    assert_eq!(format!("{h:?}"), format!("#{}", &h.hex()[..12]));
}

/// The hash of `x : 3 = 3 := refl` in a prelude whose `Nat` has the given
/// constructor names (registered as the built-in `Nat`). It mentions `Nat`
/// only through the literal.
fn literal_hash_with_nat_ctors(zero: &str, succ: &str) -> ContentHash {
    let mut g = Kernel::default();
    let _operation = g.machine.budget.start(stitchwort_core::Limits::default());
    let nat = data(&mut g, "Nat", vec![], Sort::Type(0));
    let nat_ty = Term::Data(nat, vec![]);
    check::define_ctors(
        &mut g,
        nat,
        vec![ctor(zero, vec![]), ctor(succ, vec![("n", nat_ty)])],
    )
    .expect("Nat");
    stitchwort_core::native::register_nat(&mut g, nat).expect("Nat");
    let three = || Term::Nat(Rc::new(3u32.into()));
    let ty = eq(None, three(), three());
    let id = check::declare_def(&mut g, &"x".into(), &"x".into(), &ty, true, false, span())
        .expect("type");
    check::define_def(&mut g, id, &Term::Refl).expect("body");
    def_hash(&g.ev(), id).unwrap().expect("defined")
}

#[test]
fn a_number_literal_hashes_the_nat_it_stands_for() {
    let a = literal_hash_with_nat_ctors("Zero", "Succ");
    assert_eq!(a, literal_hash_with_nat_ctors("Zero", "Succ"));
    assert_ne!(a, literal_hash_with_nat_ctors("Z", "S"));
}

/// Defines `x : (h: a = b) -> Nat = h => J (y e => Nat) 5 proof` in a fresh
/// prelude, and returns its full and proofless hashes.
fn cast_hashes(a: usize, b: usize, proof: impl Fn(&Prelude) -> Term) -> (ContentHash, ContentHash) {
    let mut p = Prelude::new();
    let ty = arrow(eq(None, p.num(a), p.num(b)), p.nat_ty());
    let motive = lam("y", lam("e", p.nat_ty()));
    let body = lam(
        "h",
        Term::J(
            Rc::new(motive),
            Rc::new(p.num(5)),
            Rc::new(proof(&p)),
            ProofMark::Unknown,
        ),
    );
    let id = check::declare_def(
        &mut p.g,
        &"x".into(),
        &"x".into(),
        &ty,
        false,
        false,
        span(),
    )
    .expect("type checks");
    check::define_def(&mut p.g, id, &body).expect("body checks");
    let g = p.g.ev();
    (
        def_hash(&g, id).unwrap().expect("defined"),
        proofless_hash(&g, id).unwrap().expect("defined"),
    )
}

/// SW-4786: rule K computes a cast into data by its ends, so the proofless
/// hash keeps them. Along `h: 2 = 3` the cast is stuck; along `byComputing`
/// at `2 = 2` it is `5`: they must not share a proofless hash. Two casts
/// between the same ends differ only in a proof the checker never looks at,
/// so they do.
#[test]
fn a_proofless_hash_keeps_a_casts_ends() {
    let refl_at = |n: usize| {
        move |p: &Prelude| Term::Ann(Rc::new(Term::Refl), Rc::new(eq(None, p.num(n), p.num(n))))
    };
    let (_, stuck) = cast_hashes(2, 3, |_| v(0));
    let (_, computes) = cast_hashes(2, 3, refl_at(2));
    assert_ne!(stuck, computes, "different ends");

    let (full_hypothesis, hypothesis) = cast_hashes(2, 2, |_| v(0));
    let (full_refl, refl) = cast_hashes(2, 2, refl_at(2));
    assert_ne!(full_hypothesis, full_refl, "the full hash keeps the proof");
    assert_eq!(hypothesis, refl, "the same ends, different proofs");
}

/// The declarations that [`every_hash`] asks for, in the order declared.
struct Program {
    p: Prelude,
    defs: Vec<DefId>,
    datas: Vec<DataId>,
    /// Declared, with no body or constructors.
    pending: (DefId, DataId),
}

/// A group of data types, a group of functions over it, an opaque function,
/// theorems that unfold it and use one another, a type with a proof in it,
/// and [`more_kinds`]: each mentions what comes before it.
fn program() -> Program {
    let mut p = Prelude::new();
    let nat = p.nat_ty();
    let group = check::declare_data_group(
        &mut p.g,
        vec![],
        Sort::Type(0),
        ["Tree", "Forest"]
            .map(|n| (n.into(), n.into(), span()))
            .to_vec(),
    )
    .expect("declares");
    let (tree, forest) = (group[0], group[1]);
    let of = |d| Term::Data(d, vec![]);
    let node = ctor("Node", vec![("label", nat.clone()), ("kids", of(forest))]);
    let more = ctor("More", vec![("first", of(tree)), ("rest", of(forest))]);
    check::define_data_group(
        &mut p.g,
        vec![
            (tree, vec![node]),
            (forest, vec![ctor("None", vec![]), more]),
        ],
    )
    .expect("Tree and Forest");

    let size = declare(&mut p.g, "size", arrow(of(tree), nat.clone()));
    let sizes = declare(&mut p.g, "sizes", arrow(of(forest), nat.clone()));
    let call = |f: DefId, x: usize| app(Term::Def(f), [v(x)]);
    let size_body = lam("t", case(0, tree, vec![(vec!["l", "k"], call(sizes, 0))]));
    let both = p.plus(call(size, 1), call(sizes, 0));
    let sizes_body = lam(
        "f",
        case(0, forest, vec![(vec![], p.num(0)), (vec!["t", "f"], both)]),
    );
    check::define_group(&mut p.g, &[(size, size_body), (sizes, sizes_body)]).expect("sizes");

    let twice = declare(&mut p.g, "twice", arrow(of(tree), nat.clone()));
    check::mark_opaque(&mut p.g, twice);
    let body = lam("t", p.plus(call(size, 0), call(size, 0)));
    check::define_def(&mut p.g, twice, &body).expect("twice");

    let mut theorem = |name: &str, unfolds: &[DefId], ty: Term, proof: Term| {
        let id = check::declare_def(
            &mut p.g,
            &name.into(),
            &name.into(),
            &ty,
            true,
            false,
            span(),
        )
        .expect("states");
        if !unfolds.is_empty() {
            check::mark_opaque(&mut p.g, id);
            check::set_unfolding(&mut p.g, id, unfolds);
        }
        check::define_def(&mut p.g, id, &proof).expect("proves");
        id
    };
    let same = |a: Term, b: Term| pi("t", of(tree), eq(Some(nat.clone()), a, b));
    let sum = app(Term::Def(p.add), [call(size, 0), call(size, 0)]);
    let by_refl = || lam("t", Term::Refl);
    let unfolded = theorem(
        "unfolded",
        &[twice],
        same(call(twice, 0), sum.clone()),
        by_refl(),
    );
    let again = theorem(
        "again",
        &[],
        same(call(twice, 0), sum),
        lam("t", call(unfolded, 0)),
    );

    let holds = |n: Term| eq(Some(nat.clone()), n.clone(), n);
    let known = data(&mut p.g, "Known", vec![], Sort::Type(0));
    let fields = vec![("tree", of(tree)), ("holds", holds(call(twice, 0)))];
    check::define_ctors(&mut p.g, known, vec![ctor("Known", fields)]).expect("Known");
    let know = define(
        &mut p.g,
        "know",
        arrow(of(tree), of(known)),
        lam("t", Term::ctor(known, 0, vec![v(0), Term::Refl])),
    )
    .expect("know");

    let (more_datas, more_defs) = more_kinds(&mut p, tree);

    let later = declare(&mut p.g, "later", arrow(of(known), nat));
    let unmade = data(&mut p.g, "Unmade", vec![], Sort::Type(0));
    let mut defs = vec![p.add, size, sizes, twice, unfolded, again, know];
    defs.extend(more_defs);
    defs.push(later);
    let mut datas = vec![p.nat, tree, forest, known];
    datas.extend(more_datas);
    datas.push(unmade);
    Program {
        p,
        defs,
        datas,
        pending: (later, unmade),
    }
}

/// What else is hashed in a way of its own: two primitives, an open goal and
/// the stand-in of a declaration with an error, a stated theorem, and a group
/// of a function and the theorem it takes a proof from. (`Float`'s primitive
/// needs the library's `Float`:
/// `hashes_asked_for_from_the_last_are_those_asked_for_in_order` in the
/// driver's `float.rs`.)
fn more_kinds(p: &mut Prelude, tree: DataId) -> (Vec<DataId>, Vec<DefId>) {
    let nat = p.nat_ty();
    let tree = Term::Data(tree, vec![]);
    let same = |n: Term| eq(Some(nat.clone()), n.clone(), n);

    // Primitives are admitted once the declarations their types may name are
    // bound; those of the two here name only `Delay`.
    for name in ["Comp", "Plus", "SigMap", "Rec"] {
        let id = data(&mut p.g, &format!("Effect.{name}"), vec![], Sort::Type(0));
        check::define_ctors(&mut p.g, id, vec![]).expect(name);
        registry::bind_data(&mut p.g, id).expect(name);
    }
    for name in ["PlusRes", "RecRes"] {
        let (path, zero) = (format!("Effect.{name}"), p.num(0));
        let id = define(&mut p.g, &path, nat.clone(), zero).expect(name);
        registry::bind_def(&mut p.g, id).expect(name);
    }
    let replies = |op: usize| arrow(v(op), ty());
    let delay_ty = pi("op", ty(), pi("res", replies(0), arrow(ty(), ty())));
    let delay = declare(&mut p.g, "Effect.Delay", delay_ty);
    partial::define_primitive(&mut p.g, delay, Primitive::Delay).expect("Delay");
    let delayed = app(Term::Def(delay), [v(3), v(2), v(1)]);
    let now_ty = ipi("a", ty(), pi("value", v(0), delayed));
    let now_ty = ipi("op", ty(), ipi("res", replies(0), now_ty));
    let now = declare(&mut p.g, "Effect.now", now_ty);
    partial::define_primitive(&mut p.g, now, Primitive::Now).expect("now");
    let none = lam("o", nat.clone());
    let waiting = app(Term::Def(delay), [nat.clone(), none, tree.clone()]);
    let waiting = define(&mut p.g, "Waiting", ty(), waiting).expect("Waiting");

    let mut assume = |name: &str, ty: &Term, label: Assumption| {
        check::assume(
            &mut p.g,
            &name.into(),
            &name.into(),
            ty,
            label,
            false,
            span(),
        )
        .expect(name)
    };
    let goal = assume(
        "open.?1",
        &arrow(tree.clone(), nat.clone()),
        Assumption::goal("open".into(), 1),
    );
    let broken = assume("broken", &nat, Assumption::error("broken".into()));
    let both = p.plus(app(Term::Def(goal), [v(0)]), Term::Def(broken));
    let relies = arrow(tree.clone(), nat.clone());
    let relies = define(&mut p.g, "relies", relies, lam("t", both)).expect("relies");

    // The statement as the checker gives it back, as a cache's entry has it,
    // with the full hash that the entry's replay records.
    let prove = |g: &mut Kernel, name: &str, ty: Term, proof: Term| {
        let id = check::declare_def(g, &name.into(), &name.into(), &ty, true, false, span())
            .expect(name);
        check::define_def(g, id, &proof).expect(name);
        id
    };
    let sizes = pi("t", tree.clone(), same(app(Term::Def(goal), [v(0)])));
    let proved = prove(&mut p.g, "proved", sizes.clone(), lam("t", Term::Refl));
    let checked = p.g.def(proved).ty().clone();
    let stated = check::admit_trusted_stated(
        &mut p.g,
        &"stated".into(),
        &"stated".into(),
        &checked,
        span(),
    )
    .expect("stated");
    let recorded = ContentHash([7; 32]);
    (p.g.ev().caches.hashes.borrow_mut()).insert(HashKey::Def(stated), recorded);
    let cites = prove(&mut p.g, "cites", sizes, Term::Def(stated));

    // count 0 = Counted 0 Refl, count (Succ m) = Counted m (holds m)
    // holds 0 = Refl,           holds (Succ m) = always (count m) (Succ m)
    let counted = data(&mut p.g, "Counted", vec![], Sort::Type(0));
    let fields = vec![("n", nat.clone()), ("holds", same(v(0)))];
    check::define_ctors(&mut p.g, counted, vec![ctor("Counted", fields)]).expect("Counted");
    let counted_ty = Term::Data(counted, vec![]);
    let always = pi("c", counted_ty.clone(), pi("n", nat.clone(), same(v(0))));
    let by_refl = lam("c", lam("n", Term::Refl));
    let always = prove(&mut p.g, "always", always, by_refl);
    let count = declare(&mut p.g, "count", arrow(nat.clone(), counted_ty));
    let all = pi("n", nat.clone(), same(v(0)));
    let holds = check::declare_def(
        &mut p.g,
        &"holds".into(),
        &"holds".into(),
        &all,
        true,
        false,
        span(),
    )
    .expect("holds");
    let call = |f: DefId| app(Term::Def(f), [v(0)]);
    let by_cases =
        |zero: Term, succ: Term| lam("n", case(0, p.nat, vec![(vec![], zero), (vec!["m"], succ)]));
    let made = |n: Term, proof: Term| Term::ctor(counted, 0, vec![n, proof]);
    let count_body = by_cases(made(p.num(0), Term::Refl), made(v(0), call(holds)));
    let next = app(Term::Def(always), [call(count), p.succ(v(0))]);
    let holds_body = by_cases(Term::Refl, next);
    check::define_group(&mut p.g, &[(count, count_body), (holds, holds_body)]).expect("count");

    let defs = vec![
        delay, now, waiting, goal, broken, relies, proved, stated, cites, always, count, holds,
    ];
    (vec![counted], defs)
}

/// Every kind of hash of every declaration of `program`, asked for from the
/// first or from the last, and listed in one order.
fn every_hash(program: &Program, last_first: bool) -> Vec<Option<ContentHash>> {
    let g = &program.p.g.ev();
    let mut renaming = Renaming::default();
    renaming.data_type("Tree", "Shrub");
    renaming.ctor("Forest", "More", "Another");
    let mut asked: Vec<Box<dyn Fn() -> Option<ContentHash> + '_>> = Vec::new();
    for &d in &program.datas {
        asked.push(Box::new(move || data_hash(g, d).unwrap()));
        asked.push(Box::new(move || proofless_data_hash(g, d).unwrap()));
        let renaming = &renaming;
        asked.push(Box::new(move || renamed_data_hash(g, d, renaming).unwrap()));
    }
    for &id in &program.defs {
        asked.push(Box::new(move || interface_hash(g, id).unwrap()));
        asked.push(Box::new(move || type_hash(g, id).unwrap()));
        asked.push(Box::new(move || def_hash(g, id).unwrap()));
        asked.push(Box::new(move || proofless_hash(g, id).unwrap()));
        let renaming = &renaming;
        asked.push(Box::new(move || renamed_def_hash(g, id, renaming).unwrap()));
    }
    let mut found: Vec<_> = match last_first {
        false => asked.iter().map(|hash| hash()).collect(),
        true => asked.iter().rev().map(|hash| hash()).collect(),
    };
    if last_first {
        found.reverse();
    }
    // Asked for again, now that all the others are known.
    let again: Vec<_> = asked.iter().map(|hash| hash()).collect();
    assert_eq!(again, found);
    found
}

/// Asked for in the order declared, a declaration refers only to ones that
/// have their hashes. Asked for from the last, those have to be found first.
#[test]
fn a_hash_is_the_same_whether_or_not_what_it_refers_to_was_hashed() {
    let (first, last) = (every_hash(&program(), false), every_hash(&program(), true));
    assert_eq!(first, last);
    let program = program();
    let g = &program.p.g.ev();
    let (def, data) = program.pending;
    assert_eq!(def_hash(g, def), Ok(None));
    assert_eq!(proofless_hash(g, def), Ok(None));
    assert_eq!(data_hash(g, data), Ok(None));
    assert_eq!(g.caches.hashes.borrow().len(), 1, "the stated theorem's");
    // Its type is made of final declarations.
    assert!(type_hash(g, def).unwrap().is_some());
}

/// Hashing `again` keeps the hashes of what it mentions, and no others: not
/// a theorem's own, which is mentioned by its statement.
#[test]
fn only_what_a_hash_is_made_from_is_kept() {
    let program = program();
    let g = &program.p.g.ev();
    let [add, size, sizes, twice, _, again, ..] = program.defs[..] else {
        unreachable!()
    };
    let [nat, tree, forest, ..] = program.datas[..] else {
        unreachable!()
    };
    g.caches.hashes.borrow_mut().clear();
    def_hash(g, again).unwrap().expect("final");
    let mut kept: Vec<String> = (g.caches.hashes.borrow().keys())
        .map(|key| match key {
            HashKey::Def(id) => format!("def {}", id.0),
            HashKey::Data(id) => format!("data {}", id.0),
        })
        .collect();
    let mut expected: Vec<String> = ([add, size, sizes, twice, again].iter())
        .map(|id| format!("def {}", id.0))
        .chain(
            [nat, tree, forest]
                .iter()
                .map(|id| format!("data {}", id.0)),
        )
        .collect();
    kept.sort();
    expected.sort();
    assert_eq!(kept, expected);
}

/// However little work hashing may do before it is stopped, what it had
/// found by then is right.
#[test]
fn a_hash_that_runs_out_leaves_the_others_right() {
    let expected = every_hash(&program(), false);
    let mut stopped = 0;
    for work in 0..200 {
        let program = program();
        {
            let g = &program.p.g.ev();
            let _op = g.machine.budget.operation(Limits {
                work,
                ..Limits::default()
            });
            for &id in program.defs.iter().rev() {
                stopped += usize::from(proofless_hash(g, id).is_err());
                stopped += usize::from(def_hash(g, id).is_err());
            }
        }
        assert_eq!(every_hash(&program, true), expected, "after {work} steps");
    }
    assert!(stopped > 0);
}

/// `f1 := f0`, `f2 := f1` and so on: hashing the last one stands on no more
/// stack than hashing the first.
#[test]
fn a_long_chain_of_definitions_is_hashed_on_little_stack() {
    let chain = || {
        let mut p = Prelude::new();
        let (nat, zero) = (p.nat_ty(), p.num(0));
        let mut ids = vec![define(&mut p.g, "f0", nat.clone(), zero).unwrap()];
        for i in 1..1000 {
            let before = Term::Def(ids[i - 1]);
            ids.push(define(&mut p.g, &format!("f{i}"), nat.clone(), before).unwrap());
        }
        (p, ids)
    };
    let (p, ids) = chain();
    let g = &p.g.ev();
    let in_order: Vec<_> = (ids.iter()).map(|id| def_hash(g, *id).unwrap()).collect();
    let (p, ids) = chain();
    let g = &p.g.ev();
    let _op = g.machine.budget.operation(Limits {
        stack: 64 * 1024,
        ..Limits::default()
    });
    assert_eq!(def_hash(g, ids[999]), Ok(in_order[999]));
}

/// The kernel admits no two definitions that mention each other but as a
/// group. Were there any, hashing them would end with an error.
#[test]
fn definitions_that_mention_each_other_outside_a_group_have_no_hash() {
    let mut p = Prelude::new();
    let (nat, zero) = (p.nat_ty(), p.num(0));
    let first = define(&mut p.g, "f", nat, zero).unwrap();
    let (a, b) = (DefId(first.0 + 1), DefId(first.0 + 2));
    for (name, mentions) in [("a", b), ("b", a)] {
        let body = Some(Rc::new(Term::Def(mentions)));
        (p.g.env).push_copy_unchecked_for_tests(first, name.into(), body);
    }
    let g = &p.g.ev();
    let _op = g.machine.budget.operation(Limits::default());
    assert_eq!(def_hash(g, a), Err(ResourceError::Nesting("hasher")));
    let kept = g.caches.hashes.borrow();
    assert!(
        ![a, b]
            .iter()
            .any(|id| kept.contains_key(&HashKey::Def(*id)))
    );
}

/// A definition failed after others that mention it were admitted, as `f`
/// is when a later companion of it is refused. Nothing that depends on it
/// has a hash: a hash without it would be the same whichever definition
/// failed.
#[test]
fn nothing_that_depends_on_a_failed_definition_has_a_hash() {
    let mut p = Prelude::new();
    let (nat, one, two) = (p.nat_ty(), p.num(1), p.num(2));
    let f = define(&mut p.g, "f", nat.clone(), one.clone()).unwrap();
    let g = define(&mut p.g, "g", nat.clone(), two).unwrap();
    let mut mentioning = |failed: DefId| {
        let call = Term::Def(failed);
        let user = define(&mut p.g, "user", nat.clone(), call.clone()).unwrap();
        let further = define(&mut p.g, "further", nat.clone(), Term::Def(user)).unwrap();
        let statement = eq(None, call.clone(), call);
        let id = check::declare_def(
            &mut p.g,
            &"same".into(),
            &"same".into(),
            &statement,
            true,
            false,
            span(),
        )
        .unwrap();
        check::define_def(&mut p.g, id, &Term::Refl).unwrap();
        [user, further, id]
    };
    let users: Vec<DefId> = [mentioning(f), mentioning(g)].concat();
    let apart = define(&mut p.g, "apart", nat, one).unwrap();
    check::fail_admitted(&mut p.g, f);
    check::fail_admitted(&mut p.g, g);
    let ev = &p.g.ev();
    for &id in &users {
        let name = ev.def(id).path();
        let interface = interface_hash(ev, id);
        assert_eq!(interface, Ok(None), "{name}");
        assert_eq!(def_hash(ev, id), Ok(None), "{name}");
        assert_eq!(proofless_hash(ev, id), Ok(None), "{name}");
        assert_eq!(
            renamed_def_hash(ev, id, &Renaming::default()),
            Ok(None),
            "{name}"
        );
    }
    assert_eq!(type_hash(ev, users[2]), Ok(None));
    assert!(def_hash(ev, apart).unwrap().is_some());
    let kept = ev.caches.hashes.borrow();
    assert!(
        !(users.iter().chain(&[f, g])).any(|id| kept.contains_key(&HashKey::Def(*id))),
        "none is kept"
    );
}

/// Which parts of a failed definition are proofs, and which are erased, has no
/// answer, also where it was asked before the failure: what goes by it is the
/// same either way (SW-9243, SW-9257).
#[test]
fn a_failed_definition_has_no_proof_positions_and_no_erasure() {
    let mut p = Prelude::new();
    let (nat, one) = (p.nat_ty(), p.num(1));
    let f = define(&mut p.g, "f", nat, one).unwrap();
    assert!(stitchwort_core::erase::proof_positions(&p.g.ev(), f).is_some());
    assert!(stitchwort_core::erase::of_def(&p.g.ev(), f).is_some());
    check::fail_admitted(&mut p.g, f);
    assert!(stitchwort_core::erase::proof_positions(&p.g.ev(), f).is_none());
    assert!(stitchwort_core::erase::of_def(&p.g.ev(), f).is_none());
}

/// The hash recorded for a stated theorem isn't made of what is here, so
/// failing one would leave it (SW-9243).
#[test]
#[should_panic(expected = "a stated theorem was failed")]
fn a_stated_theorem_is_not_failed() {
    let mut p = Prelude::new();
    let (nat, one) = (p.nat_ty(), p.num(1));
    let (name, says) = ("stated".into(), eq(Some(nat), one.clone(), one));
    let stated = check::admit_trusted_stated(&mut p.g, &name, &name, &says, span()).unwrap();
    check::fail_admitted(&mut p.g, stated);
}

/// Failing an admitted definition forgets the hashes made of it before, and
/// those of all that may mention it: what comes after it, whatever its
/// kind, and the older members of its group. The others stay.
#[test]
fn failing_a_definition_forgets_the_hashes_that_mention_it() {
    let mut p = Prelude::new();
    let (nat, one) = (p.nat_ty(), p.num(1));
    let before = define(&mut p.g, "before", nat.clone(), one.clone()).unwrap();
    let declare = |p: &mut Prelude, name: &str, ty: &Term, theorem: bool| {
        let name = name.into();
        check::declare_def(&mut p.g, &name, &name, ty, theorem, false, span()).unwrap()
    };
    // `mate := f` is in the group of `f`, and older.
    let mate = declare(&mut p, "mate", &nat, false);
    let f = declare(&mut p, "f", &nat, false);
    check::define_group(&mut p.g, &[(mate, Term::Def(f)), (f, one)]).unwrap();
    let user = define(&mut p.g, "user", nat.clone(), Term::Def(f)).unwrap();
    // A data type with a field of type `f = f`.
    let says = |of: DefId| eq(None, Term::Def(of), Term::Def(of));
    let holder = data(&mut p.g, "Holder", vec![], Sort::Type(0));
    check::define_ctors(&mut p.g, holder, vec![ctor("Hold", vec![("h", says(f))])]).unwrap();
    let holds = arrow(Term::Data(holder, vec![]), Term::Data(holder, vec![]));
    let id = define(&mut p.g, "id", holds, lam("x", v(0))).unwrap();
    let opaque = declare(&mut p, "opaque", &nat, false);
    check::mark_opaque(&mut p.g, opaque);
    check::define_def(&mut p.g, opaque, &Term::Def(f)).unwrap();
    let theorem = declare(&mut p, "theorem", &says(opaque), true);
    check::define_def(&mut p.g, theorem, &Term::Refl).unwrap();

    // Proved elsewhere: its full hash is the one recorded there.
    let one = p.num(1);
    let (name, says_one) = ("stated".into(), eq(Some(nat.clone()), one.clone(), one));
    let stated = check::admit_trusted_stated(&mut p.g, &name, &name, &says_one, span()).unwrap();

    let after = [mate, f, user, id, opaque, theorem];
    let hashes = |p: &Prelude, id: DefId| {
        let g = &p.g.ev();
        [
            def_hash(g, id).unwrap(),
            proofless_hash(g, id).unwrap(),
            interface_hash(g, id).unwrap(),
        ]
    };
    let kept = hashes(&p, before);
    let recorded = kept[0].unwrap();
    let key = HashKey::Def(stated);
    (p.g.ev().caches.hashes.borrow_mut()).insert(key, recorded);
    for id in after {
        assert!(!hashes(&p, id).contains(&None), "{}", p.g.def(id).path());
    }
    assert!(data_hash(&p.g.ev(), holder).unwrap().is_some());
    assert!(proofless_data_hash(&p.g.ev(), holder).unwrap().is_some());

    check::fail_admitted(&mut p.g, f);
    let still =
        p.g.ev()
            .caches
            .hashes
            .borrow()
            .get(&HashKey::Def(before))
            .copied();
    assert_eq!(still, kept[0], "an older definition's is kept");
    for id in after {
        assert_eq!(hashes(&p, id), [None; 3], "{}", p.g.def(id).path());
    }
    assert_eq!(def_hash(&p.g.ev(), stated), Ok(Some(recorded)));
    assert_eq!(data_hash(&p.g.ev(), holder), Ok(None));
    assert_eq!(proofless_data_hash(&p.g.ev(), holder), Ok(None));
    let later = define(&mut p.g, "later", nat, Term::Def(before)).unwrap();
    assert!(!hashes(&p, later).contains(&None));
}
