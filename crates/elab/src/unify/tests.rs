use super::*;
use crate::Elaborator;
use stitchwort_core::ProofMark;
use stitchwort_core::registry::Builtin;
use stitchwort_core::value::Apart;
use stitchwort_core::{Icit, Sort};
use stitchwort_syntax::{SourceMap, Span};

/// A fresh unifier's state, with an operation open: the kernel's stack
/// guards need one.
struct Fresh {
    g: stitchwort_core::Kernel,
    store: crate::state::MetaStore,
    attempt: Attempt,
    stats: Stats,
}

impl Default for Fresh {
    fn default() -> Fresh {
        let g = stitchwort_core::Kernel::default();
        let _operation = g
            .machine
            .budget
            .start(stitchwort_core::budget::Limits::default());
        Fresh {
            g,
            store: crate::state::MetaStore::default(),
            attempt: Attempt::default(),
            stats: Stats::default(),
        }
    }
}

impl Fresh {
    fn unifier(&self) -> Unifier<'_> {
        Unifier {
            ev: Ev {
                metas: &self.store,
                ..self.g.ev()
            },
            store: &self.store,
            attempt: &self.attempt,
            stats: &self.stats,
            instances: None,
            types: None,
        }
    }
}

fn span() -> Span {
    let mut sources = SourceMap::new();
    Span::point(sources.add("test", ""), 0)
}

/// A fresh metavariable applied to the variables at `levels`.
fn meta(g: &Unifier<'_>, levels: &[usize]) -> (usize, Value) {
    let m = g.store.new_meta(span());
    let spine = levels
        .iter()
        .map(|l| Elim::App(Value::var_unmarked(*l), Icit::Explicit))
        .collect();
    (m, Value::Neutral(Head::Meta(m), spine))
}

fn ty() -> Value {
    Value::Sort(Sort::Type(0))
}

fn eq(a: Value, b: Value) -> Value {
    Value::Eq(Rc::new(ty()).into(), Rc::new(a).into(), Rc::new(b).into())
}

fn is_var(g: &Unifier<'_>, v: &Value, level: usize) -> bool {
    matches!(force(g, v.clone()).unwrap(), Value::Neutral(Head::Var(l, _, _), s) if l == level && s.is_empty())
}

/// Which lambdas `eta_contract` contracts, by de Bruijn index: `f` is
/// free variable `f`, and a lambda only contracts when its body applies
/// something that mentions none of its binders to all of them, in order,
/// with matching implicitness.
#[test]
fn eta_contract_contracts_only_lambdas_that_apply_a_function_to_their_variables() {
    let fresh = Fresh::default();
    let g = &fresh.unifier();
    let var = |ix: usize| Rc::new(Term::Var(ix));
    let app = |f: Rc<Term>, a: Rc<Term>, icit: Icit| Rc::new(Term::App(f, a, icit));
    let lam =
        |icit: Icit, body: Rc<Term>| Rc::new(Term::Lam("x".into(), icit, body, ProofMark::Unknown));
    let (ex, im) = (Icit::Explicit, Icit::Implicit);
    let contracted = |t: Rc<Term>| eta_contract(g, &t).ok().unwrap();
    // `x y => f x y` is `f` (index 2 under two binders, 0 outside).
    let t = lam(ex, lam(ex, app(app(var(2), var(1), ex), var(0), ex)));
    assert!(matches!(contracted(t), Some(Term::Var(0))));
    // `x y => f y x` applies in the wrong order.
    let t = lam(ex, lam(ex, app(app(var(2), var(0), ex), var(1), ex)));
    assert!(contracted(t).is_none());
    // `x y => f y` is `x => f`: a lambda still.
    let t = lam(ex, lam(ex, app(var(2), var(0), ex)));
    assert!(contracted(t).is_none());
    // `x y => h x x y`: the function mentions `x`.
    let t = lam(
        ex,
        lam(
            ex,
            app(app(app(var(3), var(1), ex), var(1), ex), var(0), ex),
        ),
    );
    assert!(contracted(t).is_none());
    // `f x => f x`: the identity on `f`, whose application to `x` is not
    // a function of anything else.
    let t = lam(ex, lam(ex, app(var(1), var(0), ex)));
    assert!(contracted(t).is_none());
    // `{a} x => g {a} x` is `g`.
    let t = lam(im, lam(ex, app(app(var(2), var(1), im), var(0), ex)));
    assert!(matches!(contracted(t), Some(Term::Var(0))));
    // `{a} x => g a x`: the lambda's implicit binder is applied
    // explicitly.
    let t = lam(im, lam(ex, app(app(var(2), var(1), ex), var(0), ex)));
    assert!(contracted(t).is_none());
    // `x => f a x` is `f a`, for the free variables `f` and `a`.
    let t = lam(ex, app(app(var(2), var(1), ex), var(0), ex));
    assert!(matches!(
        contracted(t),
        Some(Term::App(ref f, ref a, _)) if matches!(**f, Term::Var(1)) && matches!(**a, Term::Var(0))
    ));
    // Not a lambda.
    assert!(contracted(app(var(1), var(0), ex)).is_none());
}

/// A `let` at level 0 whose value, after a case split, mentions the
/// variable at level 1 (a constructor's field bound after it): its
/// normal form is in a context of two variables, and folds back to the
/// `let` only where both are in scope.
#[test]
fn a_let_whose_value_mentions_a_later_variable_folds_back_where_it_is_in_scope() {
    let fresh = Fresh::default();
    let g = &fresh.unifier();
    let pair = |a: usize, b: usize| Term::Eq(None, Rc::new(Term::Var(a)), Rc::new(Term::Var(b)));
    // `level 1 = level 0`, in a context of two variables.
    let lets: Vec<Around> = vec![(0, 2, Rc::new(pair(0, 1)))];
    let folded = |term: Term, level: usize| refold(g, term, level, &lets).ok().unwrap();
    assert!(matches!(folded(pair(0, 1), 2), Term::Var(1)));
    assert!(matches!(folded(pair(1, 2), 3), Term::Var(2)));
    // Under a binder of its own.
    let under = Term::Lam(
        "y".into(),
        Icit::Explicit,
        Rc::new(pair(1, 2)),
        ProofMark::Unknown,
    );
    assert!(matches!(
        folded(under, 2),
        Term::Lam(_, _, ref body, _) if matches!(**body, Term::Var(2))
    ));
    // With only the `let` in scope, nothing is folded.
    assert!(matches!(folded(pair(0, 0), 1), Term::Eq(..)));
}

/// A `let`'s form folds an occurrence that differs from it only in a
/// proof argument, which rule I makes the same term: the kernel accepts
/// the fold whatever proof the solution was read back with
/// (docs/proposals/refold-proofs-by-type.md, stage 1).
#[test]
fn a_let_folds_back_an_occurrence_with_a_different_proof() {
    let (fresh, p) = proofs();
    let g = &fresh.unifier();
    let zero = || Term::ctor(p.n, 0, vec![]);
    let one = || Term::ctor(p.n, 1, vec![zero()]);
    let mk_q = |n: Term| Term::ctor(p.q, 0, vec![n]);
    let folds = |form: Term, occurrence: Term| {
        let lets: Vec<Around> = vec![(0, 0, Rc::new(form))];
        matches!(refold(g, occurrence, 1, &lets).ok().unwrap(), Term::Var(0))
    };
    // `ignores Z Z h`, whose `h: Q` is a proof parameter.
    let ignores = |h: Term| {
        let f = Term::app(Term::app(Term::Def(p.ignores), zero()), zero());
        Term::app(f, h)
    };
    assert!(folds(ignores(mk_q(zero())), ignores(mk_q(one()))));
    // `MkT h Z`, whose `h: Q` is a proof field.
    let mk_t = |h: Term| Term::ctor(p.t, 0, vec![h, zero()]);
    assert!(folds(mk_t(mk_q(zero())), mk_t(mk_q(one()))));
    // A data argument still has to match.
    let other = Term::app(
        Term::app(Term::app(Term::Def(p.ignores), zero()), one()),
        mk_q(zero()),
    );
    assert!(!folds(ignores(mk_q(zero())), other));
    // At the root nothing is skipped: a proof folds only itself.
    assert!(folds(mk_q(zero()), mk_q(zero())));
    assert!(!folds(mk_q(zero()), mk_q(one())));
    // `MkBox h: Box Q`, whose parameter only the proof field `h` fixes,
    // isn't worth folding: the comparison skips `h`, so `MkBox h` could
    // stand for a `MkBox h'` of another `Box` type.
    assert!(!worth_folding(
        g,
        &Term::ctor(p.boxed, 0, vec![mk_q(zero())])
    ));
}

/// [`refold`] as one [`fold_back`] pass per form in scope, in order, each
/// seeing the last one's result: what `refold` must give, however it
/// avoids passes that fold nothing.
fn refold_pass_by_pass(g: &Ev, term: Term, level: usize, lets: &[Around]) -> Term {
    let mut term = term;
    for (slot, scope, normal) in lets {
        let Some(by) = level.checked_sub(*scope) else {
            continue;
        };
        let hook = |t: &Term, under: usize| {
            crate::matching::same_shifted_but_proofs(g, normal, t, by + under, 0)
                .then(|| Term::Var(level + under - 1 - slot))
        };
        if let Some(t) = fold_back(g, &term, 0, &hook).unwrap() {
            term = t;
        }
    }
    term
}

/// `refold` gives what a pass per form in order gives where the order
/// matters: a form that occurs only once an earlier one has folded a part
/// of it, two forms that occur at the same place (the earlier wins), and
/// an earlier form folding the parts of a later one, which then no longer
/// occurs.
#[test]
fn refold_folds_in_the_order_of_its_forms() {
    let fresh = Fresh::default();
    let g = &fresh.unifier();
    let nat = |n: u32| Term::Nat(Rc::new(n.into()));
    let eq = |a: Term, b: Term| Term::Eq(None, Rc::new(a), Rc::new(b));
    let cases: Vec<(Vec<Around>, Term)> = vec![
        // `1`, then `x0 = 2`, which `1 = 2` becomes once `1` is folded.
        (
            vec![
                (0, 0, Rc::new(nat(1))),
                (1, 1, Rc::new(eq(Term::Var(0), nat(2)))),
            ],
            eq(nat(1), nat(2)),
        ),
        // Two forms of `5`.
        (
            vec![(0, 0, Rc::new(nat(5))), (1, 0, Rc::new(nat(5)))],
            eq(nat(5), nat(5)),
        ),
        // `7`, then `7 = 7`, which no longer occurs once `7` is folded.
        (
            vec![(0, 0, Rc::new(nat(7))), (1, 0, Rc::new(eq(nat(7), nat(7))))],
            eq(nat(7), nat(7)),
        ),
        // A form that occurs, one that doesn't, and one that does.
        (
            vec![
                (0, 0, Rc::new(nat(1))),
                (1, 0, Rc::new(nat(9))),
                (0, 0, Rc::new(nat(2))),
            ],
            eq(nat(1), eq(nat(9), nat(2))),
        ),
        // The same the other way round: `7 = 7` folds whole.
        (
            vec![(0, 0, Rc::new(eq(nat(7), nat(7)))), (1, 0, Rc::new(nat(7)))],
            eq(nat(7), eq(nat(7), nat(7))),
        ),
    ];
    for (lets, term) in cases {
        let expected = refold_pass_by_pass(g, term.clone(), 2, &lets);
        let got = refold(g, term, 2, &lets).ok().unwrap();
        assert_eq!(format!("{got:?}"), format!("{expected:?}"));
    }
}

/// `refold` makes no pass for a form that occurs nowhere in the term, and
/// compares a sub-term only with the forms of its shape (SW-7333): before,
/// each form in scope cost a walk of the whole term, comparing it with
/// every sub-term.
#[cfg(feature = "test-bypass")]
#[test]
fn refold_passes_only_for_the_forms_that_occur() {
    let fresh = Fresh::default();
    let g = &fresh.unifier();
    let nat = |n: u32| Term::Nat(Rc::new(n.into()));
    let eq = |a: Term, b: Term| Term::Eq(None, Rc::new(a), Rc::new(b));
    // A term of 60 nested function types over variables.
    let term = (0..60).fold(Term::Var(0), |body, i| {
        Term::Pi(
            "x".into(),
            Icit::Explicit,
            Rc::new(Term::Var(i % 3)),
            Rc::new(body),
            ProofMark::Unknown,
        )
    });
    let lets = |k: usize| -> Vec<Around> {
        (0..k)
            .map(|i| (i, 0, Rc::new(eq(nat(i as u32), nat(i as u32)))))
            .collect()
    };
    let work = |term: Term, lets: &[Around]| {
        crate::work_counts::reset();
        let folded = refold(g, term, lets.len(), lets).ok().unwrap();
        let counts = crate::work_counts::counts();
        (folded, counts.refold_passes, counts.refold_compared)
    };
    for k in [10, 20] {
        let (_, passes, compared) = work(term.clone(), &lets(k));
        assert_eq!((passes, compared), (0, 0), "{k} forms");
    }
    // The last form occurs: one pass.
    let with = Term::Pi(
        "x".into(),
        Icit::Explicit,
        Rc::new(eq(nat(19), nat(19))),
        Rc::new(term),
        ProofMark::Unknown,
    );
    let (folded, passes, _) = work(with, &lets(20));
    assert_eq!(passes, 1);
    assert!(matches!(folded, Term::Pi(_, _, ref a, _, _) if matches!(**a, Term::Var(0))));
}

// Proof irrelevance (docs/proposals/proof-irrelevance.md §7.5, §8)

fn proofs() -> (Fresh, proof_fixture::Proofs) {
    let mut fresh = Fresh::default();
    let ids = proof_fixture::build(&mut fresh.g);
    (fresh, ids)
}

fn numeral(p: &proof_fixture::Proofs, k: usize) -> Value {
    (0..k).fold(Value::Ctor(p.n, 0, Vec::new().into()), |n, _| {
        Value::Ctor(p.n, 1, [n].into())
    })
}

/// Test 11: nothing is solved from inside a proof field, and a whole
/// proof argument that is an unknown is solved.
#[test]
fn an_unknown_inside_a_proof_field_is_not_solved() {
    let (fresh, p) = proofs();
    let g = &fresh.unifier();
    let mk_box = |v: Value| Value::Ctor(p.boxed, 0, [v].into());
    let mk_q = |v: Value| Value::Ctor(p.q, 0, [v].into());
    let (m, m_value) = meta(g, &[]);
    assert!(unify(g, 0, &mk_box(mk_q(m_value)), &mk_box(mk_q(numeral(&p, 3)))).unwrap());
    assert!(g.meta_solution(m).is_none());
    // Paired: the whole field an unknown.
    let (whole, whole_value) = meta(g, &[]);
    let proof = mk_q(numeral(&p, 3));
    assert!(unify(g, 0, &mk_box(whole_value), &mk_box(proof.clone())).unwrap());
    assert!(conv(g, 0, &g.meta_solution(whole).expect("solved"), &proof).unwrap());
}

/// Test 11b: nothing read from inside a skipped proof reaches a later
/// relevant field.
#[test]
fn nothing_flows_out_of_a_proof_field() {
    let (fresh, p) = proofs();
    let g = &fresh.unifier();
    let mk_q = |v: Value| Value::Ctor(p.q, 0, [v].into());
    let three = numeral(&p, 3);
    let (m, m_value) = meta(g, &[]);
    let (k, k_value) = meta(g, &[]);
    let lhs = Value::Ctor(p.t, 0, [mk_q(m_value.clone()), m_value].into());
    let rhs = Value::Ctor(p.t, 0, [mk_q(three.clone()), k_value].into());
    assert!(unify(g, 0, &lhs, &rhs).unwrap());
    let solved_as_three = |m: usize| {
        g.meta_solution(m)
            .is_some_and(|v| conv(g, 0, &v, &three).unwrap())
    };
    assert!(!solved_as_three(m) && !solved_as_three(k));
    // Paired: with the first field data, `?m := 3`, then `?k := 3`.
    let (m, m_value) = meta(g, &[]);
    let (k, k_value) = meta(g, &[]);
    let lhs = Value::Ctor(p.t2, 0, [m_value.clone(), m_value].into());
    let rhs = Value::Ctor(p.t2, 0, [three.clone(), k_value].into());
    assert!(unify(g, 0, &lhs, &rhs).unwrap());
    assert!(solved_as_three(m) && solved_as_three(k));
}

/// Test 28, under rule I: `pick` returns a proof, so `pick ?n (MkBox p)`
/// and `pick ?n (MkBox q)` are equal unlooked at, and nothing inside is
/// solved, even where the arguments would say what `?n` is (the
/// inference E2 gives up, docs/proposals/full-proof-irrelevance.md §7).
/// The kernel agrees at every solution: there both are proofs too.
#[test]
fn calls_of_a_proof_are_equal_by_rule_i() {
    let (fresh, p) = proofs();
    let g = &fresh.unifier();
    let proof = |l: usize| Value::var_marked(l, ProofMark::Proof);
    let call = |f: DefId, n: Value, x: Value| {
        let f = eval(g, &[], &Term::Def(f)).unwrap();
        let f = apply_icit(g, f, n, Icit::Explicit).unwrap();
        apply_icit(g, f, Value::Ctor(p.boxed, 0, [x].into()), Icit::Explicit).unwrap()
    };
    let z = || Value::Ctor(p.n, 0, Vec::new().into());
    let (n, n_value) = meta(g, &[]);
    let (a, b) = (
        call(p.pick, n_value.clone(), proof(0)),
        call(p.pick, n_value, proof(1)),
    );
    assert!(unify(g, 2, &a, &b).unwrap());
    assert!(g.meta_solution(n).is_none());
    let (n, n_value) = meta(g, &[2]);
    let a = call(p.pick, n_value, proof(0));
    assert!(unify(g, 3, &a, &call(p.pick, Value::var_unmarked(2), proof(0))).unwrap());
    assert!(g.meta_solution(n).is_none());
    for f in [p.pick, p.pick2] {
        let (a, b) = (call(f, z(), proof(0)), call(f, z(), proof(1)));
        assert!(conv(g, 2, &a, &b).unwrap());
    }
}

/// An argument after a `J` is compared, as every argument is.
#[test]
fn an_argument_after_a_j_is_unified() {
    let (fresh, p) = proofs();
    let g = &fresh.unifier();
    let spine = |last: usize| {
        let elims = vec![
            Elim::App(Value::var_unmarked(0), Icit::Explicit),
            Elim::J {
                motive: Box::new(Value::var_unmarked(1)),
                base: Box::new(Value::var_unmarked(2)),
                result: ProofMark::Unknown,
                ends: None,
            },
            Elim::App(Value::var_unmarked(last), Icit::Explicit),
        ];
        Value::Neutral(Head::Def(p.ignores), elims.into())
    };
    assert!(!unify(g, 5, &spine(3), &spine(4)).unwrap());
}

#[test]
fn solves_a_pattern() {
    let fresh = Fresh::default();
    let g = &fresh.unifier();
    // ?m x0 x1 = x1, so ?m = a b => b
    let (m, lhs) = meta(g, &[0, 1]);
    assert!(unify(g, 2, &lhs, &Value::var_unmarked(1)).unwrap());
    let solution = g.meta_solution(m).expect("solved");
    let applied = apply_icit(
        g,
        apply_icit(g, solution, Value::var_unmarked(5), Icit::Explicit).unwrap(),
        Value::var_unmarked(7),
        Icit::Explicit,
    )
    .unwrap();
    assert!(is_var(g, &applied, 7));
}

/// A kernel with `first: Type -> Type -> Type := a b => a`, gluing on.
fn with_first() -> (Fresh, stitchwort_core::DefId) {
    let mut fresh = Fresh::default();
    let g = &mut fresh.g;
    let ty_term = Term::Sort(Sort::Type(0));
    let arrow = |a: Term, b: Term| {
        Term::Pi(
            "_".into(),
            Icit::Explicit,
            Rc::new(a),
            Rc::new(b),
            ProofMark::Unknown,
        )
    };
    let fn_ty = arrow(ty_term.clone(), arrow(ty_term.clone(), ty_term));
    let id = stitchwort_core::check::declare_def(
        g,
        &"first".into(),
        &"first".into(),
        &fn_ty,
        false,
        false,
        span(),
    )
    .expect("declared");
    let body = Term::Lam(
        "a".into(),
        Icit::Explicit,
        Rc::new(Term::Lam(
            "b".into(),
            Icit::Explicit,
            Rc::new(Term::Var(1)),
            ProofMark::Unknown,
        )),
        ProofMark::Unknown,
    );
    stitchwort_core::check::define_def(g, id, &body).expect("defined");
    g.machine.glue.set(true);
    (fresh, id)
}

/// `first x_a x_b`, glued, with `level` variables in scope.
fn first_of(g: &Ev, id: stitchwort_core::DefId, level: usize, a: usize, b: usize) -> Value {
    let env: Vec<Value> = (0..level).map(Value::var_unmarked).collect();
    let call = Term::app(
        Term::app(Term::Def(id), Term::Var(level - 1 - a)),
        Term::Var(level - 1 - b),
    );
    let value = eval(g, &env, &call).unwrap();
    assert!(matches!(value, Value::Call(..)));
    value
}

#[test]
fn a_solution_is_written_with_the_call_folded() {
    let (fresh, id) = with_first();
    let g = &fresh.unifier();
    // ?m x0 x1 = first x0 x1, so ?m = a b => first a b, not a b => a.
    let (m, lhs) = meta(g, &[0, 1]);
    assert!(unify(g, 2, &lhs, &first_of(g, id, 2, 0, 1)).unwrap());
    #[allow(clippy::disallowed_methods)]
    let solution = quote_folded(g, 0, &g.meta_solution(m).expect("solved")).unwrap();
    assert!(
        solution
            .subterms()
            .any(|(t, _)| matches!(t, Term::Def(d) if *d == id)),
        "{solution:?}"
    );
}

/// An unknown only in an argument a call drops (`first x0 ?n`) doesn't
/// stop the solution being zonked: the call is unfolded, within the
/// fallback's budget, and the unknown goes with it.
#[test]
fn an_unknown_only_in_a_dropped_argument_is_unfolded_away() {
    let (fresh, id) = with_first();
    let g = &fresh.unifier();
    let (n, _) = meta(g, &[]);
    let (m, lhs) = meta(g, &[0]);
    let call = Term::app(Term::app(Term::Def(id), Term::Var(0)), Term::Meta(n));
    let call = eval(g, &[Value::var_unmarked(0)], &call).unwrap();
    assert!(unify(g, 1, &lhs, &call).unwrap());
    let solution = quote_as_written(g, 0, &g.meta_solution(m).expect("solved")).unwrap();
    assert!(
        solution
            .subterms()
            .any(|(t, _)| matches!(t, Term::Meta(k) if *k == n)),
        "{solution:?}"
    );
    let zonked = zonk(g, 1, &Term::app(Term::Meta(m), Term::Var(0))).expect("unfolded");
    assert!(matches!(zonked, Term::Var(0)), "{zonked:?}");
    assert!(g.meta_solution(n).is_none());
}

#[test]
fn a_call_whose_arguments_are_out_of_scope_is_written_unfolded() {
    let (fresh, id) = with_first();
    let g = &fresh.unifier();
    // ?m x0 = first x0 x1: `x1` can't be in the solution, but
    // `first x0 x1` unfolds to `x0`, so ?m = a => a.
    let (m, lhs) = meta(g, &[0]);
    assert!(unify(g, 2, &lhs, &first_of(g, id, 2, 0, 1)).unwrap());
    let solution = g.meta_solution(m).expect("solved");
    let applied = apply_icit(g, solution, Value::var_unmarked(5), Icit::Explicit).unwrap();
    assert!(is_var(g, &applied, 5));
}

#[test]
fn solves_from_either_side() {
    let fresh = Fresh::default();
    let g = &fresh.unifier();
    let (m, rhs) = meta(g, &[]);
    assert!(unify(g, 0, &ty(), &rhs).unwrap());
    assert!(matches!(
        g.meta_solution(m),
        Some(Value::Sort(Sort::Type(0)))
    ));
}

#[test]
fn refuses_a_circular_solution() {
    let fresh = Fresh::default();
    let g = &fresh.unifier();
    // ?m x0 = (?m x0 = x0) has no finite solution.
    let (m, lhs) = meta(g, &[0]);
    assert!(!unify(g, 1, &lhs, &eq(lhs.clone(), Value::var_unmarked(0))).unwrap());
    assert!(g.meta_solution(m).is_none());
}

/// `?m` against `(?m.fst, x)`, for a two-field type with eta by shape
/// (`T2`, not declared as a record): rule 1 could compare `?m.fst` with
/// itself and `?m.snd` with `x`, but the unifier never expands an
/// unknown into a constructor of new ones (record-eta.md §8.1), so this
/// fails by the occurs check, from either side, rather than looping.
#[test]
fn an_unknown_against_a_pair_of_its_own_field_is_circular() {
    let mut fresh = Fresh::default();
    let fixture = proof_fixture::build(&mut fresh.g);
    assert!(fresh.g.env.data(fixture.t2).eta());
    let g = &fresh.unifier();
    let (m, unknown) = meta(g, &[]);
    let pair = Value::Ctor(
        fixture.t2,
        0,
        [
            stitchwort_core::value::project(fixture.t2, 0, unknown.clone()),
            Value::var_unmarked(0),
        ]
        .into(),
    );
    assert!(!unify(g, 1, &unknown, &pair).unwrap());
    assert!(!unify(g, 1, &pair, &unknown).unwrap());
    assert!(g.meta_solution(m).is_none());
}

#[test]
fn refuses_a_solution_mentioning_a_variable_out_of_scope() {
    let fresh = Fresh::default();
    let g = &fresh.unifier();
    // ?m only receives x0, so it can't be x1.
    let (m, lhs) = meta(g, &[0]);
    assert!(!unify(g, 2, &lhs, &Value::var_unmarked(1)).unwrap());
    assert!(g.meta_solution(m).is_none());
}

#[test]
fn refuses_a_spine_that_repeats_a_variable() {
    let fresh = Fresh::default();
    let g = &fresh.unifier();
    // ?m x0 x0 = x0 has two solutions (a b => a and a b => b), so neither is chosen.
    let (m, lhs) = meta(g, &[0, 0]);
    assert!(!unify(g, 1, &lhs, &Value::var_unmarked(0)).unwrap());
    assert!(g.meta_solution(m).is_none());
}

#[test]
fn solves_a_spine_that_repeats_a_variable_when_the_other_side_ignores_it() {
    let fresh = Fresh::default();
    let g = &fresh.unifier();
    // ?m x0 x0 = Type has one solution, `a b => Type`.
    let (m, lhs) = meta(g, &[0, 0]);
    assert!(unify(g, 1, &lhs, &ty()).unwrap());
    assert!(g.meta_solution(m).is_some());
}

/// `?m` applied to the variables `levels`, the first `scope` of them the
/// scope it was made in and the rest arguments given to it since, with
/// its type recorded as `of`.
fn meta_applied_past_scope(
    g: &Unifier<'_>,
    levels: &[usize],
    scope: usize,
    of: Value,
) -> (usize, Value) {
    let (m, value) = meta(g, levels);
    g.store.set_meta_type(m, of, scope);
    g.store.set_meta_scope(m, levels[..scope].into());
    (m, value)
}

#[test]
fn a_variable_in_scope_and_given_as_an_argument_is_read_as_the_argument() {
    let fresh = Fresh::default();
    let g = &fresh.unifier();
    // ?m x0 | x0 = x0 (made with x0 in scope, then applied to it): of
    // `a b => a` and `a b => b`, the argument's.
    let (m, lhs) = meta_applied_past_scope(g, &[0, 0], 1, ty());
    // Only as a last resort: the plain comparison chooses neither.
    assert!(!unify(g, 1, &lhs, &Value::var_unmarked(0)).unwrap());
    assert!(g.meta_solution(m).is_none());
    assert!(reading(g, 1, &lhs, &Value::var_unmarked(0)));
    let solution = g.meta_solution(m).expect("solved");
    let applied = apply_icit(
        g,
        apply_icit(g, solution, Value::var_unmarked(5), Icit::Explicit).unwrap(),
        Value::var_unmarked(7),
        Icit::Explicit,
    )
    .unwrap();
    assert!(is_var(g, &applied, 7));
    // With a variable that isn't repeated before it in the scope and
    // after it among the arguments: ?m x0 x1 | x1 x2 = x1 x0 x2.
    let (m, lhs) = meta_applied_past_scope(g, &[0, 1, 1, 2], 2, ty());
    let rhs = [0, 2].into_iter().fold(Value::var_unmarked(1), |f, l| {
        apply_icit(g, f, Value::var_unmarked(l), Icit::Explicit).unwrap()
    });
    assert!(reading(g, 3, &lhs, &rhs));
    assert!(g.meta_solution(m).is_some());
}

/// [`unify_reading_arguments`] of `a` and `b`.
#[track_caller]
fn reading(g: &Unifier<'_>, level: usize, a: &Value, b: &Value) -> bool {
    unify_reading_arguments(g, level, a, b, std::panic::Location::caller()).unwrap()
}

#[test]
fn a_variable_repeated_otherwise_is_still_refused() {
    let fresh = Fresh::default();
    let g = &fresh.unifier();
    // Both in the scope, both arguments, or three times: no reading of
    // `x0` is the one meant.
    for (levels, scope) in [
        (&[0, 0][..], 2),
        (&[0, 0], 0),
        (&[0, 0, 0], 1),
        (&[0, 0, 0], 2),
    ] {
        let (m, lhs) = meta_applied_past_scope(g, levels, scope, ty());
        assert!(!reading(g, 1, &lhs, &Value::var_unmarked(0)));
        assert!(g.meta_solution(m).is_none());
    }
    // An argument that isn't a variable is no pattern, in scope or not.
    let (m, lhs) = meta_with_a_term(g);
    g.store.set_meta_type(m, ty(), 1);
    g.store.set_meta_scope(m, [0].into());
    assert!(!reading(g, 1, &lhs, &Value::var_unmarked(0)));
    assert!(g.meta_solution(m).is_none());
}

#[test]
fn the_argument_is_not_read_where_the_solution_might_be_ill_typed() {
    let fresh = Fresh::default();
    let g = &fresh.unifier();
    // The unknown's type mentions the variable: `rhs`'s type may too,
    // other than through the argument.
    let (m, lhs) = meta_applied_past_scope(g, &[0, 0], 1, Value::var_unmarked(0));
    assert!(!reading(g, 1, &lhs, &Value::var_unmarked(0)));
    assert!(g.meta_solution(m).is_none());
    // The other side mentions x1, in scope after x0: its type may
    // mention x0 (`h: P x0`). ?m x0 x1 | x0 = x1.
    let (m, lhs) = meta_applied_past_scope(g, &[0, 1, 0], 2, ty());
    assert!(!reading(g, 2, &lhs, &Value::var_unmarked(1)));
    assert!(g.meta_solution(m).is_none());
    // The other side mentions an unknown, which may depend on x0 either
    // way. ?m x0 | x0 = (x0 = ?n x0).
    let (m, lhs) = meta_applied_past_scope(g, &[0, 0], 1, ty());
    let (n, other) = meta(g, &[0]);
    assert!(!reading(g, 1, &lhs, &eq(Value::var_unmarked(0), other)));
    assert!(g.meta_solution(m).is_none());
    assert!(g.meta_solution(n).is_none());
}

#[test]
fn the_argument_is_not_read_out_of_the_context_the_unknown_was_made_in() {
    let fresh = Fresh::default();
    let g = &fresh.unifier();
    // Made over x0 and x1 with a type that mentions x1, under a lambda
    // since applied to x2: ?m x0 x2 | x2 = x2. The recorded type's x1
    // is the spine's x2, which the levels don't show.
    let (m, lhs) = meta(g, &[0, 2, 2]);
    g.store.set_meta_type(m, Value::var_unmarked(1), 2);
    g.store.set_meta_scope(m, [0, 1].into());
    assert!(!reading(g, 3, &lhs, &Value::var_unmarked(2)));
    assert!(g.meta_solution(m).is_none());
    // And with no scope recorded.
    let (m, lhs) = meta(g, &[0, 0]);
    g.store.set_meta_type(m, ty(), 1);
    assert!(!reading(g, 1, &lhs, &Value::var_unmarked(0)));
    assert!(g.meta_solution(m).is_none());
}

/// `?m x0 (x0 = x0)`, the second argument not a variable.
fn meta_with_a_term(g: &Unifier<'_>) -> (usize, Value) {
    let m = g.store.new_meta(span());
    let spine = [
        Elim::App(Value::var_unmarked(0), Icit::Explicit),
        Elim::App(
            eq(Value::var_unmarked(0), Value::var_unmarked(0)),
            Icit::Explicit,
        ),
    ]
    .into_iter()
    .collect();
    (m, Value::Neutral(Head::Meta(m), spine))
}

#[test]
fn solves_an_ignorable_argument_that_is_not_a_variable() {
    let fresh = Fresh::default();
    let g = &fresh.unifier();
    // A proof's unknown whose statement doesn't depend on its second
    // argument (SW-323): ?m x0 (x0 = x0) = x0 is solved by `a b => a`.
    let (m, lhs) = meta_with_a_term(g);
    g.store.set_meta_ignorable(m, Rc::from([false, true]));
    assert!(unify(g, 1, &lhs, &Value::var_unmarked(0)).unwrap());
    let solution = g.meta_solution(m).expect("solved");
    let applied = apply_icit(
        g,
        apply_icit(g, solution, Value::var_unmarked(5), Icit::Explicit).unwrap(),
        Value::var_unmarked(7),
        Icit::Explicit,
    )
    .unwrap();
    assert!(is_var(g, &applied, 5));
}

#[test]
fn an_unknown_that_may_ignore_is_left_for_the_other() {
    // ?a x0 = ?b x0 x1, either way round, where ?a may ignore x0: ?b is
    // solved with ?a, so ?a keeps what it may ignore (SW-3890). Solving
    // ?a instead would prune x1 from ?b into a new unknown without it.
    for flipped in [false, true] {
        let fresh = Fresh::default();
        let g = &fresh.unifier();
        let (a, lhs) = meta(g, &[0]);
        g.store.set_meta_ignorable(a, Rc::from([true]));
        let (b, rhs) = meta(g, &[0, 1]);
        let (l, r) = if flipped { (&rhs, &lhs) } else { (&lhs, &rhs) };
        assert!(unify(g, 2, l, r).unwrap());
        assert!(g.meta_solution(a).is_none());
        assert!(g.meta_solution(b).is_some());
    }
}

#[test]
fn refuses_an_argument_that_is_not_a_variable_unless_ignorable() {
    let fresh = Fresh::default();
    let g = &fresh.unifier();
    let (m, lhs) = meta_with_a_term(g);
    assert!(!unify(g, 1, &lhs, &Value::var_unmarked(0)).unwrap());
    assert!(g.meta_solution(m).is_none());
    let (m, lhs) = meta_with_a_term(g);
    g.store.set_meta_ignorable(m, Rc::from([true, false]));
    assert!(!unify(g, 1, &lhs, &Value::var_unmarked(0)).unwrap());
    assert!(g.meta_solution(m).is_none());
}

#[test]
fn the_same_metavariable_needs_matching_arguments() {
    let fresh = Fresh::default();
    let g = &fresh.unifier();
    let (_, a) = meta(g, &[0, 1]);
    let b = match &a {
        Value::Neutral(head, _) => Value::Neutral(
            *head,
            vec![
                Elim::App(Value::var_unmarked(1), Icit::Explicit),
                Elim::App(Value::var_unmarked(0), Icit::Explicit),
            ]
            .into(),
        ),
        _ => unreachable!(),
    };
    assert!(unify(g, 2, &a, &a.clone()).unwrap());
    assert!(!unify(g, 2, &a, &b).unwrap());
}

#[test]
fn prunes_dependencies_that_a_solution_cannot_have() {
    let fresh = Fresh::default();
    let g = &fresh.unifier();
    // ?a = (?b x0 = Type), where ?a can't depend on x0. Pruning solves
    // ?b := _ => ?c, so the equation has the solution ?a := (?c = Type).
    let (a, lhs) = meta(g, &[]);
    let (b, b_applied) = meta(g, &[0]);
    assert!(unify(g, 1, &lhs, &eq(b_applied.clone(), ty())).unwrap());
    assert!(g.meta_solution(a).is_some());
    assert!(g.meta_solution(b).is_some());
    match force(g, b_applied).unwrap() {
        Value::Neutral(Head::Meta(c), spine) => {
            assert_ne!(c, b);
            assert!(spine.is_empty(), "?c doesn't depend on x0");
        }
        other => panic!("expected ?b x0 to reduce to a new metavariable, got {other:?}"),
    }
}

#[test]
fn zonk_reports_an_unsolved_metavariable() {
    let fresh = Fresh::default();
    let g = &fresh.unifier();
    let (m, _) = meta(g, &[]);
    assert_eq!(
        zonk(g, 0, &Term::Meta(m)).err(),
        Some(ZonkError::Unsolved(m))
    );
}

#[test]
fn zonk_substitutes_and_normalises_a_solution() {
    let fresh = Fresh::default();
    let g = &fresh.unifier();
    let (m, lhs) = meta(g, &[0]);
    assert!(unify(g, 1, &lhs, &Value::var_unmarked(0)).unwrap());
    // ?m x0 with ?m = a => a zonks to x0.
    let term = Term::app(Term::Meta(m), Term::Var(0));
    let zonked = zonk(g, 1, &term).expect("solved");
    assert!(matches!(zonked, Term::Var(0)), "{zonked:?}");
}

/// An unknown solved with a deep value: constructors nested 200 deep
/// around a variable, a field of another constructor, are written back
/// as the same terms (`rename_in`, SW-3133).
#[test]
fn a_solution_is_written_back_from_a_deep_value() {
    let (fresh, p) = proofs();
    let g = &fresh.unifier();
    let depth = 200;
    let succs = (0..depth).fold(Value::var_unmarked(0), |n, _| {
        Value::Ctor(p.n, 1, [n].into())
    });
    let zero = Value::Ctor(p.n, 0, Vec::new().into());
    let rhs = Value::Ctor(p.t2, 0, [zero, succs].into());
    let (m, lhs) = meta(g, &[0]);
    assert!(unify(g, 1, &lhs, &rhs).unwrap());
    let solved = zonk(g, 1, &Term::app(Term::Meta(m), Term::Var(0))).expect("solved");
    let Term::Ctor(d, 0, fields) = &solved else {
        panic!("{solved:?}")
    };
    assert_eq!(*d, p.t2);
    assert!(matches!(*fields[0], Term::Ctor(_, 0, _)), "{solved:?}");
    let mut t: &Term = &fields[1];
    for _ in 0..depth {
        let Term::Ctor(d, 1, fields) = t else {
            panic!("{t:?}")
        };
        assert_eq!(*d, p.n);
        t = &fields[0];
    }
    assert!(matches!(t, Term::Var(0)), "{t:?}");
}

/// Past `LOOK_AHEAD_DEPTH`, zonking goes down only the parts with
/// something to replace: all the way to an unknown at the bottom, and
/// not into a deep part with none, which is kept as it was.
#[test]
fn zonk_goes_down_a_deep_term_only_where_it_changes() {
    let fresh = Fresh::default();
    let g = &fresh.unifier();
    let (m, lhs) = meta(g, &[0]);
    assert!(unify(g, 1, &lhs, &Value::var_unmarked(0)).unwrap());
    let solved = Term::app(Term::Meta(m), Term::Var(0));
    let wrap = |t: Term, n: usize| (0..n).fold(t, |t, _| Term::app(Term::Var(0), t));
    let zonked = zonk(g, 1, &wrap(solved.clone(), 100)).expect("solved");
    assert_eq!(
        format!("{zonked:?}"),
        format!("{:?}", wrap(Term::Var(0), 100))
    );
    let deep = Rc::new(wrap(Term::Var(0), 100_000));
    let term = Term::Ann(Rc::new(solved), deep.clone());
    let zonked = zonk(g, 1, &term).expect("solved");
    let Term::Ann(e, t) = &zonked else {
        panic!("an annotation")
    };
    assert!(matches!(**e, Term::Var(0)), "{e:?}");
    assert!(Rc::ptr_eq(t, &deep), "kept as it was");
}

/// `Empty` and `Effect.doneIn`, bound as the built-ins `empty_row_done`
/// reads: a bare `Fresh` has neither.
fn empty_row_fixture() -> (Fresh, stitchwort_core::DataId, DefId) {
    use stitchwort_core::check::{self, CtorDecl};
    let mut fresh = Fresh::default();
    let g = &mut fresh.g;
    let row = check::declare_data(
        g,
        "Effect.Effects".into(),
        "Effect.Effects".into(),
        Vec::new(),
        Sort::Type(0),
        span(),
    )
    .expect("the row data type");
    check::define_ctors(
        g,
        row,
        vec![CtorDecl {
            name: "Empty".into(),
            fields: Vec::new(),
            result: Vec::new(),
            implicit: Vec::new(),
            braced: false,
        }],
    )
    .expect("Empty");
    let done = check::declare_def(
        g,
        &"Effect.doneIn".into(),
        &"Effect.doneIn".into(),
        &Term::Sort(Sort::Type(0)),
        false,
        false,
        span(),
    )
    .expect("doneIn");
    check::define_def(g, done, &Term::Data(row, Vec::new())).expect("doneIn's body");
    assert_eq!(
        stitchwort_core::registry::bind_data(g, row),
        Some(Builtin::Row)
    );
    assert_eq!(
        stitchwort_core::registry::bind_def(g, done),
        Some(Builtin::DoneIn)
    );
    (fresh, row, done)
}

/// `doneIn Empty v` is another node `Changing` marks (`empty_row_done`):
/// below the look-ahead depth and with no metavariable near it, zonking
/// still goes down to it and replaces it with `v`, while a deeper part
/// with nothing to change is kept as it was.
#[test]
fn zonk_goes_down_to_an_empty_row_done_below_the_look_ahead_depth() {
    let (fresh, row, done) = empty_row_fixture();
    let g = &fresh.unifier();
    let wrap = |t: Term, n: usize| (0..n).fold(t, |t, _| Term::app(Term::Var(0), t));
    let head = Term::App(
        Rc::new(Term::Def(done)),
        Rc::new(Term::Sort(Sort::Type(0))),
        Icit::Implicit,
    );
    let once = Term::App(
        Rc::new(head),
        Rc::new(Term::Ctor(row, 0, Vec::new())),
        Icit::Explicit,
    );
    let term = Term::App(Rc::new(once), Rc::new(Term::Var(0)), Icit::Explicit);
    assert!(
        matches!(empty_row_done(g, &term), Some(Term::Var(0))),
        "the fixture is the case `empty_row_done` takes apart"
    );
    let deep = Rc::new(wrap(term, 100));
    let before = g.machine.budget.total_work();
    let zonked = zonk(g, 1, &deep).expect("zonked");
    let steps = g.machine.budget.total_work() - before;
    assert_eq!(
        format!("{zonked:?}"),
        format!("{:?}", wrap(Term::Var(0), 100)),
        "`doneIn Empty v` is `v`, 100 levels down"
    );
    assert!(
        steps < 1_000,
        "went down only to the node that changes: {steps} steps"
    );
    // A sibling far deeper with nothing to change is kept, not rebuilt.
    let huge = Rc::new(wrap(Term::Var(0), 100_000));
    let ann = Term::Ann(deep.clone(), huge.clone());
    let zonked = zonk(g, 1, &ann).expect("zonked");
    let Term::Ann(e, t) = &zonked else {
        panic!("an annotation")
    };
    assert_eq!(format!("{e:?}"), format!("{:?}", wrap(Term::Var(0), 100)));
    assert!(Rc::ptr_eq(t, &huge), "kept as it was");
}

/// The kept read-back of a solution that mentions no variable (SW-7623) is
/// not used after that solution, or one it went through, is taken back or
/// replaced, nor for an unknown that reuses the number.
#[test]
fn a_kept_solution_is_not_read_after_it_changes() {
    let fresh = Fresh::default();
    let g = &fresh.unifier();
    // As while elaborating: nothing is kept without it.
    g.machine.glue.set(true);
    let universe = |i: u32| Term::Sort(Sort::Type(i));
    let constant = |i: u32| eval(g, &[], &lam(universe(i))).unwrap();
    let at_x = |m: usize| Term::app(Term::Meta(m), Term::Var(0));
    let read = |m: usize| match zonk(g, 1, &at_x(m)) {
        Ok(Term::Sort(Sort::Type(i))) => Some(i),
        Ok(other) => panic!("{other:?}"),
        Err(_) => None,
    };
    let before = g.store.mark();
    // `?outer` is solved by `?inner`, and `?inner` by a universe.
    let (outer, inner) = (meta(g, &[0]).0, meta(g, &[0]).0);
    let through = eval(g, &[], &lam(at_x(inner))).unwrap();
    g.store.solve_meta(outer, through);
    let len = g.store.meta_trail.borrow().len();
    g.store.solve_meta(inner, constant(1));
    assert_eq!((read(outer), read(inner)), (Some(1), Some(1)));
    assert!(g.store.closed_solution(outer, 1).is_some(), "kept");
    // A failed attempt's solution undone.
    undo_since(g, len);
    assert_eq!((read(outer), read(inner)), (None, None));
    g.store.solve_meta(inner, constant(2));
    assert_eq!((read(outer), read(inner)), (Some(2), Some(2)));
    // One solution taken back alone.
    g.store.take_back(&[inner]);
    assert_eq!((read(outer), read(inner)), (None, None));
    g.store.solve_meta(inner, constant(3));
    assert_eq!((read(outer), read(inner)), (Some(3), Some(3)));
    // Replaced where it stands.
    g.store.solve_meta(inner, constant(4));
    assert_eq!((read(outer), read(inner)), (Some(4), Some(4)));
    // The unknowns dropped, and their numbers used again.
    g.store.restore(before);
    let again = meta(g, &[0]).0;
    assert_eq!(again, outer);
    g.store.solve_meta(again, constant(5));
    assert_eq!(read(again), Some(5));
}

/// `x => y => Type 1`, read at one argument and then at two: `y => Type 1`,
/// then `Type 1`, though neither mentions a variable in scope.
#[test]
fn a_solution_kept_at_one_number_of_arguments_is_not_read_at_another() {
    let fresh = Fresh::default();
    let g = &fresh.unifier();
    g.machine.glue.set(true);
    let m = meta(g, &[0]).0;
    let solution = eval(g, &[], &lam(lam(sort(1)))).unwrap();
    g.store.solve_meta(m, solution);
    let one = Term::app(Term::Meta(m), Term::Var(1));
    let two = Term::app(one.clone(), Term::Var(0));
    let read = zonk(g, 2, &one).expect("solved");
    assert!(matches!(read, Term::Lam(..)), "{read:?}");
    let read = zonk(g, 2, &two).expect("solved");
    assert!(matches!(read, Term::Sort(Sort::Type(1))), "{read:?}");
}

/// `x => x`, read with one variable in scope and then with two: index 0,
/// then index 1.
#[test]
fn a_solution_that_mentions_a_variable_is_not_kept() {
    let fresh = Fresh::default();
    let g = &fresh.unifier();
    g.machine.glue.set(true);
    let m = meta(g, &[0]).0;
    let solution = eval(g, &[], &lam(Term::Var(0))).unwrap();
    g.store.solve_meta(m, solution);
    for level in [1, 2] {
        let outermost = Term::Var(level - 1);
        let read = zonk(g, level, &Term::app(Term::Meta(m), outermost)).expect("solved");
        assert!(matches!(read, Term::Var(ix) if ix == level - 1), "{read:?}");
    }
}

/// `first (Type 1) (Type 0)`, that call while gluing and `Type 1` without.
#[test]
fn a_solution_kept_while_gluing_is_not_read_without() {
    let (fresh, first) = with_first();
    let g = &fresh.unifier();
    let m = meta(g, &[0]).0;
    let call = Term::app(Term::app(Term::Def(first), sort(1)), sort(0));
    let solution = eval(g, &[], &lam(call)).unwrap();
    g.store.solve_meta(m, solution);
    for glue in [true, false, true] {
        g.machine.glue.set(glue);
        let read = zonk(g, 1, &Term::app(Term::Meta(m), Term::Var(0))).expect("solved");
        let folded = matches!(read, Term::App(..));
        assert_eq!(folded, glue, "{read:?}");
    }
}

/// `x => ?inner`, read before `?inner` is solved and after: solving one
/// more takes nothing back, so the epoch doesn't move.
#[test]
fn a_solution_that_mentions_an_unknown_is_not_kept() {
    let fresh = Fresh::default();
    let g = &fresh.unifier();
    g.machine.glue.set(true);
    let (outer, inner) = (meta(g, &[0]).0, meta(g, &[]).0);
    let solution = eval(g, &[], &lam(Term::Meta(inner))).unwrap();
    g.store.solve_meta(outer, solution);
    let at_x = Term::app(Term::Meta(outer), Term::Var(0));
    assert!(zonk(g, 1, &at_x).is_err(), "`?inner` isn't solved");
    g.store.solve_meta(inner, eval(g, &[], &sort(1)).unwrap());
    let read = zonk(g, 1, &at_x).expect("solved");
    assert!(matches!(read, Term::Sort(Sort::Type(1))), "{read:?}");
}

/// Only an unknown applied to distinct variables, outermost first, has its
/// solution kept: gaps are fine, a repeat or another order isn't.
#[test]
fn a_solution_is_kept_only_for_distinct_variables_in_order() {
    let applied = |indices: &[usize]| {
        (indices.iter()).fold(Term::Meta(7), |f, ix| Term::app(f, Term::Var(*ix)))
    };
    assert_eq!(zonk::as_made(&applied(&[])), Some((7, 0)));
    assert_eq!(zonk::as_made(&applied(&[3, 1, 0])), Some((7, 3)));
    assert_eq!(zonk::as_made(&applied(&[1, 1])), None);
    assert_eq!(zonk::as_made(&applied(&[0, 1])), None);
    assert_eq!(zonk::as_made(&Term::app(applied(&[1]), sort(0))), None);
}

/// Nor after a definition it calls is opened or sealed: `?m` is solved by
/// `pick (y => Type 1) (Type 0)`, where `pick := h => h` is opaque, which is
/// that call while `pick` is sealed and `Type 1` while it is open.
#[test]
fn a_kept_solution_is_not_read_after_a_definition_is_opened_or_sealed() {
    let mut fresh = Fresh::default();
    let arrow = pi(Icit::Explicit, sort(5), sort(5));
    let pick = stitchwort_core::check::declare_def(
        &mut fresh.g,
        &"pick".into(),
        &"pick".into(),
        &pi(Icit::Explicit, arrow.clone(), arrow),
        false,
        false,
        span(),
    )
    .expect("declared");
    stitchwort_core::check::mark_opaque(&mut fresh.g, pick);
    stitchwort_core::check::define_def(&mut fresh.g, pick, &lam(Term::Var(0))).expect("defined");
    let g = &fresh.unifier();
    g.machine.glue.set(true);
    let m = meta(g, &[0]).0;
    let call = Term::app(Term::app(Term::Def(pick), lam(sort(1))), sort(0));
    let solution = eval(g, &[], &lam(call)).unwrap();
    g.store.solve_meta(m, solution);
    let open_now = || {
        let read = zonk(g, 1, &Term::app(Term::Meta(m), Term::Var(0))).expect("solved");
        assert!(g.store.closed_solution(m, 1).is_some(), "kept");
        match read {
            Term::Sort(Sort::Type(1)) => true,
            Term::App(..) => false,
            other => panic!("{other:?}"),
        }
    };
    let open = &g.machine.transparent;
    assert!(!open_now());
    let guard = g.store.open_only(open, Rc::from([pick]));
    assert!(open_now());
    drop(guard);
    assert!(!open_now());
    let guard = g.store.open_only(open, Rc::from([]));
    assert!(!open_now());
    g.store.open_also(open, pick);
    assert!(open_now());
    g.store.forget_opened_from(open, pick.0);
    assert!(!open_now());
    drop(guard);
}

fn closed(g: &Unifier<'_>, t: &Term) -> Value {
    eval(g, &[], t).unwrap()
}

fn pi(i: Icit, a: Term, b: Term) -> Term {
    Term::Pi("x".into(), i, Rc::new(a), Rc::new(b), ProofMark::Unknown)
}

fn lam(b: Term) -> Term {
    Term::Lam("x".into(), Icit::Explicit, Rc::new(b), ProofMark::Unknown)
}

fn sort(i: u32) -> Term {
    Term::Sort(Sort::Type(i))
}

#[test]
fn refuses_to_unify_things_that_differ_anywhere() {
    let fresh = Fresh::default();
    let g = &fresh.unifier();
    let refl_eq = |a: Term, b: Term| Term::Eq(Some(Rc::new(sort(1))), Rc::new(a), Rc::new(b));
    let differ = [
        (
            pi(Icit::Explicit, sort(0), sort(0)),
            pi(Icit::Explicit, sort(1), sort(0)),
        ),
        (
            pi(Icit::Explicit, sort(0), sort(0)),
            pi(Icit::Explicit, sort(0), sort(1)),
        ),
        (
            pi(Icit::Explicit, sort(0), sort(0)),
            pi(Icit::Implicit, sort(0), sort(0)),
        ),
        (lam(Term::Var(0)), lam(sort(0))),
        (lam(lam(Term::Var(1))), lam(lam(Term::Var(0)))),
        (refl_eq(sort(0), sort(0)), refl_eq(sort(1), sort(0))),
        (refl_eq(sort(0), sort(0)), refl_eq(sort(0), sort(1))),
        (Term::Refl, sort(0)),
    ];
    for (a, b) in &differ {
        assert!(
            !unify(g, 0, &closed(g, a), &closed(g, b)).unwrap(),
            "{a:?} vs {b:?}"
        );
        assert!(
            !unify(g, 0, &closed(g, b), &closed(g, a)).unwrap(),
            "{b:?} vs {a:?}"
        );
        assert!(
            unify(g, 0, &closed(g, a), &closed(g, a)).unwrap(),
            "{a:?} vs itself"
        );
    }
    // Eta: `x => f x` unifies with `f`, but `x y => f y x` doesn't.
    let f = Value::var_unmarked(0);
    let eta = eval(
        g,
        std::slice::from_ref(&f),
        &lam(Term::app(Term::Var(1), Term::Var(0))),
    )
    .unwrap();
    assert!(unify(g, 1, &eta, &f).unwrap());
    assert!(unify(g, 1, &f, &eta).unwrap());
    let flipped = eval(
        g,
        std::slice::from_ref(&f),
        &lam(lam(Term::app(
            Term::app(Term::Var(2), Term::Var(0)),
            Term::Var(1),
        ))),
    )
    .unwrap();
    assert!(!unify(g, 1, &flipped, &f).unwrap());
}

#[test]
fn spines_must_match_in_length_and_elements() {
    let fresh = Fresh::default();
    let g = &fresh.unifier();
    let x = Value::var_unmarked(0);
    let applied = |args: Vec<usize>| {
        Value::Neutral(
            Head::Var(0, Apart::NONE, ProofMark::Unknown),
            args.into_iter()
                .map(|l| Elim::App(Value::var_unmarked(l), Icit::Explicit))
                .collect(),
        )
    };
    assert!(unify(g, 3, &applied(vec![1, 2]), &applied(vec![1, 2])).unwrap());
    assert!(!unify(g, 3, &applied(vec![1, 2]), &applied(vec![2, 1])).unwrap());
    assert!(!unify(g, 3, &applied(vec![1]), &applied(vec![1, 2])).unwrap());
    assert!(!unify(g, 3, &x, &Value::var_unmarked(1)).unwrap());
    let stuck = |motive: Value| {
        Value::Neutral(
            Head::Var(0, Apart::NONE, ProofMark::Unknown),
            vec![Elim::J {
                motive: Box::new(motive),
                base: Box::new(ty()),
                result: ProofMark::Unknown,
                ends: None,
            }]
            .into(),
        )
    };
    assert!(unify(g, 1, &stuck(ty()), &stuck(ty())).unwrap());
    assert!(!unify(g, 1, &stuck(ty()), &stuck(Value::Sort(Sort::Prop))).unwrap());
}

#[test]
fn solutions_can_contain_binders() {
    let fresh = Fresh::default();
    let g = &fresh.unifier();
    // ?m x0 = (y => x0), so ?m = a => y => a.
    let (m, lhs) = meta(g, &[0]);
    let rhs = eval(g, &[Value::var_unmarked(0)], &lam(Term::Var(1))).unwrap();
    assert!(unify(g, 1, &lhs, &rhs).unwrap());
    let solution = g.meta_solution(m).expect("solved");
    let applied = apply_icit(
        g,
        apply_icit(g, solution, Value::var_unmarked(5), Icit::Explicit).unwrap(),
        Value::var_unmarked(9),
        Icit::Explicit,
    )
    .unwrap();
    assert!(is_var(g, &applied, 5));
    // ?n x0 = ((y : Type) -> x0), a function type mentioning the argument.
    let (n, lhs) = meta(g, &[0]);
    let rhs = eval(
        g,
        &[Value::var_unmarked(0)],
        &pi(Icit::Explicit, sort(0), Term::Var(1)),
    )
    .unwrap();
    assert!(unify(g, 1, &lhs, &rhs).unwrap());
    assert!(g.meta_solution(n).is_some());
}

#[test]
fn pruning_keeps_the_arguments_a_solution_may_mention() {
    let fresh = Fresh::default();
    let g = &fresh.unifier();
    // With x0, x1, x2 in scope: ?a x0 x2 = (?b x0 x1 x2 = Type). ?b can't
    // depend on x1, but it may depend on x0 and x2, in that order.
    let (_, lhs) = meta(g, &[0, 2]);
    let (b, b_applied) = meta(g, &[0, 1, 2]);
    assert!(unify(g, 3, &lhs, &eq(b_applied.clone(), ty())).unwrap());
    assert!(g.meta_solution(b).is_some());
    match force(g, b_applied).unwrap() {
        Value::Neutral(Head::Meta(_), spine) => {
            let kept: Vec<bool> = spine
                .iter()
                .map(|e| matches!(e, Elim::App(v, _) if is_var(g, v, 0)))
                .collect();
            assert_eq!(spine.len(), 2, "x1 was pruned");
            assert_eq!(kept, vec![true, false], "x0 first, then x2");
            assert!(matches!(&spine[1], Elim::App(v, _) if is_var(g, v, 2)));
        }
        other => panic!("expected a new metavariable, got {other:?}"),
    }
}

#[test]
fn zonk_works_under_binders() {
    let fresh = Fresh::default();
    let g = &fresh.unifier();
    let (m, lhs) = meta(g, &[]);
    assert!(unify(g, 0, &lhs, &ty()).unwrap());
    // x => ?m, inside a case branch with two fields.
    let term = lam(Term::Meta(m));
    assert!(
        matches!(zonk(g, 0, &term), Ok(Term::Lam(_, _, ref body, _)) if matches!(**body, Term::Sort(_)))
    );
    // ?id x0 = x0, used inside a case branch with two fields.
    let (id, id_applied) = meta(g, &[0]);
    assert!(unify(g, 1, &id_applied, &Value::var_unmarked(0)).unwrap());
    let branch = Term::Case(
        0,
        stitchwort_core::DataId(0),
        vec![stitchwort_core::term::Branch {
            names: vec!["a".into(), "b".into()],
            body: Some(Rc::new(Term::app(Term::Meta(id), Term::Var(0)))),
        }]
        .into(),
    );
    match zonk(g, 1, &branch) {
        Ok(Term::Case(_, _, ref branches)) => {
            assert!(
                matches!(branches[0].body.as_deref(), Some(Term::Var(0))),
                "{:?}",
                branches[0].body
            );
        }
        other => panic!("expected a case, got {other:?}"),
    }
}

// Compact lists (docs/proposals/compact-text.md): unifying against one
// solves metavariables exactly as unifying against its expansion does.

use stitchwort_core::chars::{self, Chars, CompactText};

/// A kernel with `List` and `Char` registered as data types 0 and 1. (No
/// declarations: unification only compares constructors.)
/// `List` and `Char` as rule I needs to see them, their sorts and field
/// sorts: `Char`'s second field is a proof, as the library's is.
fn text_globals() -> (Fresh, CompactText) {
    let mut fresh = Fresh::default();
    let g = &mut fresh.g;
    let n = proof_fixture::data(g, "N", vec![], stitchwort_core::Sort::Type(0));
    let q = proof_fixture::data(g, "Q", vec![], stitchwort_core::Sort::Prop);
    let char_data = proof_fixture::data(g, "Char", vec![], stitchwort_core::Sort::Type(0));
    let list = proof_fixture::data(g, "List", vec![], stitchwort_core::Sort::Type(0));
    let (n_ty, q_ty) = (Term::data(n, vec![]), Term::data(q, vec![]));
    stitchwort_core::check::define_ctors(g, n, vec![proof_fixture::ctor("Z", vec![])]).expect("N");
    stitchwort_core::check::define_ctors(g, q, vec![proof_fixture::ctor("MkQ", vec![])])
        .expect("Q");
    stitchwort_core::check::define_ctors(
        g,
        char_data,
        vec![proof_fixture::ctor(
            "MkChar",
            vec![("code", n_ty), ("valid", q_ty)],
        )],
    )
    .expect("Char");
    let char_ty = Term::data(char_data, vec![]);
    stitchwort_core::check::define_ctors(
        g,
        list,
        vec![
            proof_fixture::ctor("Nil", vec![]),
            proof_fixture::ctor(
                "Cons",
                vec![("head", char_ty), ("tail", Term::data(list, vec![]))],
            ),
        ],
    )
    .expect("List");
    let text = CompactText::new(list, char_data);
    fresh.g.env.set_text_unchecked_for_tests(text.clone());
    (fresh, text)
}

fn compact(text: &str) -> Value {
    Value::Chars(Chars::whole(text.chars().collect()))
}

/// The expansion, built from constructors.
fn expanded(t: &CompactText, text: &str) -> Value {
    let mut list = Value::Ctor(t.list, 0, Vec::new().into());
    for c in text.chars().rev() {
        list = Value::Ctor(t.list, 1, [chars::char_value(t, c), list].into());
    }
    list
}

fn cons(t: &CompactText, head: Value, tail: Value) -> Value {
    Value::Ctor(t.list, 1, [head, tail].into())
}

fn mk_char(t: &CompactText, code: Value, proof: Value) -> Value {
    Value::Ctor(t.char, 0, [code, proof].into())
}

fn quoted(g: &Unifier<'_>, v: Value) -> String {
    format!("{:?}", quote_internal(g, 0, &v).unwrap())
}

#[test]
fn cons_of_metavariables_against_a_compact_list() {
    for compact_side in [true, false] {
        let (fresh, t) = text_globals();
        let g = &fresh.unifier();
        let t = &t;
        let (c, c_value) = meta(g, &[]);
        let (tail, tail_value) = meta(g, &[]);
        let lhs = cons(t, c_value, tail_value);
        let rhs = if compact_side {
            compact("ab")
        } else {
            expanded(t, "ab")
        };
        assert!(unify(g, 0, &lhs, &rhs).unwrap());
        let c = g.meta_solution(c).unwrap();
        let tail = g.meta_solution(tail).unwrap();
        assert_eq!(quoted(g, c), quoted(g, chars::char_value(t, 'a')));
        if compact_side {
            // The rest of the same range.
            assert!(matches!(&tail, Value::Chars(r) if r.as_slice() == ['b']));
        }
        assert!(stitchwort_core::value::conv(g, 0, &tail, &expanded(t, "b")).unwrap());
        // Consistent: the solved left side is the right side.
        assert!(unify(g, 0, &lhs, &compact("ab")).unwrap());
        assert!(!unify(g, 0, &lhs, &compact("ac")).unwrap());
    }
}

#[test]
fn a_metavariable_is_solved_with_the_compact_list_itself() {
    let (fresh, _) = text_globals();
    let g = &fresh.unifier();
    let (m, lhs) = meta(g, &[]);
    assert!(unify(g, 0, &lhs, &compact("abc")).unwrap());
    assert_eq!(
        format!("{:?}", zonk(g, 0, &Term::Meta(m)).unwrap()),
        r#"Chars(Chars("abc"))"#
    );
}

/// `Cons (MkChar ?n ?p) Nil ~ "a"`, with `?n` solved before, after, or
/// differently.
#[test]
fn character_and_proof_metavariables_before_and_after_solving() {
    for (first, expect) in [(None, true), (Some(97u32), true), (Some(98), false)] {
        for compact_side in [true, false] {
            let (fresh, t) = text_globals();
            let g = &fresh.unifier();
            let t = &t;
            let (n, n_value) = meta(g, &[]);
            let (p, p_value) = meta(g, &[]);
            if let Some(code) = first {
                let code = stitchwort_core::native::nat_value(code.into());
                assert!(unify(g, 0, &n_value, &code).unwrap());
            }
            let nil = Value::Ctor(t.list, 0, Vec::new().into());
            let lhs = cons(t, mk_char(t, n_value.clone(), p_value), nil);
            let rhs = if compact_side {
                compact("a")
            } else {
                expanded(t, "a")
            };
            assert_eq!(unify(g, 0, &lhs, &rhs).unwrap(), expect, "{first:?}");
            if expect {
                assert_eq!(quoted(g, g.meta_solution(n).unwrap()), "Nat(97)");
                assert_eq!(quoted(g, g.meta_solution(p).unwrap()), "Refl");
                // Afterwards, `?n` can't be anything else.
                let other = stitchwort_core::native::nat_value(98u32.into());
                assert!(!unify(g, 0, &n_value, &other).unwrap());
            }
        }
    }
}

/// A character holding a proof variable is the character the compact
/// list holds, against the compact list as against its expansion: its
/// proof field is a proof, equal to `byComputing` by rule I (docs/core.md,
/// "Proof irrelevance"). The fixture once had no `Char` data, which hid
/// the field's sort and made the two differ.
#[test]
fn a_rigid_proof_field_is_equal_by_rule_i() {
    let (fresh, t) = text_globals();
    let g = &fresh.unifier();
    let t = &t;
    let code = stitchwort_core::native::nat_value(97u32.into());
    let nil = Value::Ctor(t.list, 0, Vec::new().into());
    let lhs = cons(t, mk_char(t, code, Value::var_unmarked(0)), nil);
    assert!(unify(g, 1, &lhs, &compact("a")).unwrap());
    assert!(unify(g, 1, &lhs, &expanded(t, "a")).unwrap());
    assert!(unify(g, 1, &compact("a"), &lhs).unwrap());
}

#[test]
fn compact_lists_unify_by_their_characters() {
    let (fresh, t) = text_globals();
    let g = &fresh.unifier();
    let t = &t;
    let ab: Rc<[char]> = "xaby".chars().collect();
    let middle = Value::Chars(Chars::new(ab, 1, 3).unwrap());
    assert!(unify(g, 0, &middle, &compact("ab")).unwrap());
    assert!(unify(g, 0, &middle, &expanded(t, "ab")).unwrap());
    assert!(!unify(g, 0, &middle, &compact("abc")).unwrap());
    assert!(!unify(g, 0, &middle, &expanded(t, "a")).unwrap());
    // A cons cell in front of a compact tail.
    let mixed = cons(t, chars::char_value(t, 'a'), compact("b"));
    assert!(unify(g, 0, &mixed, &compact("ab")).unwrap());
    assert!(unify(g, 0, &compact("ab"), &mixed).unwrap());
    assert!(!unify(g, 0, &mixed, &compact("ba")).unwrap());
}

#[test]
fn identical_functions_unify_without_solving_anything() {
    let fresh = Fresh::default();
    let g = &fresh.unifier();
    // `x => ?m y x`, twice, with different values for the variable
    // the body doesn't use.
    let (m, _) = meta(g, &[]);
    let body = || {
        Rc::new(Term::App(
            Rc::new(Term::App(
                Rc::new(Term::Meta(m)),
                Rc::new(Term::Var(1)),
                Icit::Explicit,
            )),
            Rc::new(Term::Var(0)),
            Icit::Explicit,
        ))
    };
    let lam = |unused: usize| {
        Value::Lam(
            "x".into(),
            Icit::Explicit,
            Closure {
                env: vec![Value::var_unmarked(unused), Value::var_unmarked(3)].into(),
                body: body(),
            },
            ProofMark::Unknown,
        )
    };
    let before = g.machine.budget.total_work();
    assert!(unify(g, 4, &lam(0), &lam(1)).unwrap());
    // The shortcut charges a step per pair of parts it compares
    // (`value::identical_within`), and runs neither body.
    assert_eq!(
        g.machine.budget.total_work() - before,
        8,
        "the shortcut's walk, nothing run"
    );
    assert!(g.meta_solution(m).is_none());
}

/// SW-919: `?p t Type = t ?g` isn't a pattern; matching the last
/// arguments pairs `Type` (a type) with `?g`. If `?g` is known to be a
/// function, they can't be equal and nothing is solved; if its type is
/// unknown, or a sort, the last arguments are matched as before.
#[test]
fn matching_last_arguments_refuses_values_of_different_types() {
    let attempt = |g_ty: Option<Value>| {
        let fresh = Fresh::default();
        let g = &fresh.unifier();
        let (p, _) = meta(g, &[]);
        let (m, unknown) = meta(g, &[]);
        if let Some(t) = g_ty {
            g.store.set_meta_type(m, t, 0);
        }
        let left = Value::Neutral(
            Head::Meta(p),
            vec![
                Elim::App(Value::var_unmarked(0), Icit::Explicit),
                Elim::App(ty(), Icit::Explicit),
            ]
            .into(),
        );
        // `t`, the variable at level 0, applied to `?g`.
        let right = Value::Neutral(
            Head::Var(0, Apart::NONE, ProofMark::Unknown),
            vec![Elim::App(unknown, Icit::Explicit)].into(),
        );
        let same = unify(g, 1, &left, &right).unwrap();
        (
            same,
            g.meta_solution(m).is_some(),
            g.meta_solution(p).is_some(),
        )
    };
    let function = Value::Pi(
        "x".into(),
        Icit::Explicit,
        Rc::new(ty()).into(),
        Closure {
            env: Vec::new().into(),
            body: Rc::new(Term::Sort(Sort::Type(0))),
        },
        ProofMark::Unknown,
    );
    assert_eq!(attempt(Some(function)), (false, false, false));
    assert_eq!(attempt(None), (true, true, true));
    assert_eq!(
        attempt(Some(Value::Sort(Sort::Type(1)))),
        (true, true, true)
    );
}

/// SW-924: `?m x Type = t ?m` isn't a pattern; matching the last
/// arguments pairs `Type` with `?m` itself and solves it, so `?m x` would
/// apply `Type` (a panic in core, found by search). They differ instead.
#[test]
fn matching_last_arguments_that_solves_the_head_with_a_non_function_fails() {
    let fresh = Fresh::default();
    let g = &fresh.unifier();
    let (m, unknown) = meta(g, &[]);
    let left = Value::Neutral(
        Head::Meta(m),
        vec![
            Elim::App(Value::var_unmarked(0), Icit::Explicit),
            Elim::App(ty(), Icit::Explicit),
        ]
        .into(),
    );
    let right = Value::Neutral(
        Head::Var(0, Apart::NONE, ProofMark::Unknown),
        vec![Elim::App(unknown, Icit::Explicit)].into(),
    );
    assert!(!unify(g, 1, &left, &right).unwrap());
}

fn pending_of(ms: &[usize]) -> HashSet<usize> {
    ms.iter().copied().collect()
}

/// Stage 6: a pair that fails only at a pending unknown (here a
/// placeholder, frozen until filled) is set aside, and the rest of the
/// comparison goes on and keeps what it solves: `?p = ?x` against
/// `Type = Type` is `Blocked` on `?p`, with `?x` solved.
#[test]
fn a_pair_on_a_pending_unknown_waits_and_the_rest_is_solved() {
    let fresh = Fresh::default();
    let g = &fresh.unifier();
    let (p, placeholder) = meta(g, &[]);
    let (x, unknown) = meta(g, &[]);
    g.store.mirrors.set(p, None, None);
    let a = eq(placeholder.clone(), unknown);
    let b = eq(ty(), ty());
    assert!(
        !unify(g, 0, &a, &b).unwrap(),
        "frozen: the boolean form fails"
    );
    let answer = unify_waiting(g, 0, &a, &b, &pending_of(&[p])).unwrap();
    let Answer::Blocked(pairs) = answer else {
        panic!("blocked")
    };
    assert_eq!(pairs.len(), 1);
    assert!(matches!(force(g, pairs[0].a.clone()).unwrap(),
        Value::Neutral(Head::Meta(m), _) if m == p));
    assert!(g.meta_solution(p).is_none(), "never solved by unification");
    assert!(g.meta_solution(x).is_some(), "the rest is solved");
}

/// Stage 6: only a pending unknown makes a pair wait. A rigid mismatch
/// is `No` even with pending unknowns elsewhere, and a pair stuck on an
/// ordinary unknown fails as it always has; with nothing pending the
/// answer is the boolean form's.
#[test]
fn only_pending_unknowns_make_a_comparison_wait() {
    let fresh = Fresh::default();
    let g = &fresh.unifier();
    let (p, placeholder) = meta(g, &[]);
    let (q, other) = meta(g, &[]);
    g.store.mirrors.set(p, None, None);
    g.store.mirrors.set(q, None, None);
    let pending = pending_of(&[p]);
    // Type 0 against Type 1: rigid.
    let rigid = unify_waiting(g, 0, &ty(), &Value::Sort(Sort::Type(1)), &pending).unwrap();
    assert!(matches!(rigid, Answer::No));
    // A frozen unknown the queue doesn't own (`q` not pending).
    let a = eq(other.clone(), ty());
    let b = eq(ty(), ty());
    assert!(matches!(
        unify_waiting(g, 0, &a, &b, &pending).unwrap(),
        Answer::No
    ));
    // With `p` pending, the same shape waits.
    let a = eq(placeholder, ty());
    assert!(matches!(
        unify_waiting(g, 0, &a, &b, &pending).unwrap(),
        Answer::Blocked(_)
    ));
    assert!(matches!(
        unify_waiting(g, 0, &ty(), &ty(), &pending).unwrap(),
        Answer::Yes
    ));
}

/// An unknown that can't be solved only because a placeholder is applied to
/// a variable out of its scope waits for that placeholder; one that can't be
/// solved for another reason doesn't (SW-6466, SW-6497).
#[test]
fn an_unknown_waits_only_for_what_a_placeholder_is_applied_to() {
    let fresh = Fresh::default();
    let g = &fresh.unifier();
    let (p, placeholder) = meta(g, &[0, 1]);
    g.store.mirrors.set(p, None, None);
    let pending = pending_of(&[p]);
    let answer = |a: &Value, b: &Value| unify_waiting(g, 2, a, b, &pending).unwrap();
    let (m, unknown) = meta(g, &[0]);
    // `?m x` against `?p x y = x`: `y` is only an argument of `?p`.
    let inside = eq(placeholder.clone(), Value::var_unmarked(0));
    assert!(matches!(answer(&unknown, &inside), Answer::Blocked(_)));
    assert!(matches!(answer(&inside, &unknown), Answer::Blocked(_)));
    // `?p x y = y` mentions `y` whatever `?p` is.
    let outside = eq(placeholder.clone(), Value::var_unmarked(1));
    assert!(matches!(answer(&unknown, &outside), Answer::No));
    // `?p x y = ?m x` mentions `?m` itself.
    let itself = eq(placeholder, unknown.clone());
    assert!(matches!(answer(&unknown, &itself), Answer::No));
    // `?f (?g x)` isn't an unknown applied to variables.
    let (f, _) = meta(g, &[]);
    let argument = Elim::App(unknown.clone(), Icit::Explicit);
    let nested = Value::Neutral(Head::Meta(f), std::iter::once(argument).collect());
    assert!(matches!(answer(&nested, &inside), Answer::No));
    assert!(g.meta_solution(m).is_none() && g.meta_solution(p).is_none());
}

/// Stage 6: a comparison nested in a pair answers for itself, so it is
/// the outer pair that waits: `unify` inside `unify_waiting` sets nothing
/// aside, and leaves the waiting state as it found it.
#[test]
fn a_nested_comparison_answers_for_itself() {
    let fresh = Fresh::default();
    let g = &fresh.unifier();
    let (p, placeholder) = meta(g, &[]);
    g.store.mirrors.set(p, None, None);
    let waiting = Scoped::set(&g.attempt.waiting, Some(Vec::new()));
    let pending = Scoped::set(&g.attempt.pending, pending_of(&[p]));
    assert!(!unify(g, 0, &placeholder, &ty()).unwrap());
    drop(pending);
    assert_eq!(waiting.finish().map(|w| w.len()), Some(0));
}

/// `two`, a `decreasing` definition whose call stays folded, and `count`,
/// which computes to such a call.
const TWO: &str = "import Std (Nat)

def two (x: Nat): Nat
    decreasing x
:=
  match x with
    | Zero => 2
    | Succ m => two m [decreasing := Nat.leRefl (Succ m)]

def count: (b: Bool) → Nat
  | True => two 0
  | False => 0

def yes: Bool := True
";

/// The core loaded, and [`TWO`]: `test` runs on a thread with room for it.
fn with_core_and_two(test: impl FnOnce(&Elaborator, DefId) + Send + 'static) {
    with_core_and(TWO, |e| test(e, e.lookup_def("two").expect("two")));
}

/// The core and the program `text` loaded: `test` runs on a thread with room
/// for it.
fn with_core_and(text: &'static str, test: impl FnOnce(&Elaborator) + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(move || {
            let mut sources = SourceMap::new();
            let file = sources.add("<prelude>", crate::prelude());
            let module =
                stitchwort_syntax::parse_module(file, crate::prelude()).expect("the core parses");
            let mut e = crate::Elaborator::test_elaborator();
            e.unit.loading_prelude = true;
            let errors = |ds: Vec<stitchwort_syntax::Diagnostic>| {
                ds.into_iter()
                    .filter(|d| d.severity == stitchwort_syntax::Severity::Error)
                    .collect::<Vec<_>>()
            };
            assert!(
                errors(e.elaborate_module(&module)).is_empty(),
                "the core checks"
            );
            e.finish_core(crate::prelude()).expect("a complete core");
            e.unit.loading_prelude = false;
            let file = sources.add("program", text);
            let module = stitchwort_syntax::parse_module(file, text).expect("parses");
            let found = errors(e.elaborate_module(&module));
            assert!(found.is_empty(), "{found:#?}");
            test(&e);
        })
        .expect("a thread")
        .join()
        .expect("the test passes");
}

/// Rule E's record of sums with nothing to read is dropped once an
/// unknown in one is solved, and again once that's undone (SW-2875).
#[test]
fn a_sum_is_read_again_once_its_unknown_is_solved() {
    with_core_and_two(|e, two| {
        let g = &e.unifier();
        let add = g.env.registry().def(Builtin::Add).expect("Nat.add");
        let (m, unknown) = meta(g, &[]);
        let inner = nat_add::call(add, Value::var_unmarked(1), unknown);
        let sum = nat_add::call(add, Value::var_unmarked(0), inner);
        // One outermost comparison's record, as `run` keeps it.
        let _memo = Scoped::set(&g.attempt.call_memo, Some(CallMemo::default()));
        assert!(reread_sum(g, &sum).unwrap().is_none());
        let trail = g.store.meta_trail.borrow().len();
        let call = Term::app(Term::Def(two), Term::Nat(Rc::new(BigUint::from(0u32))));
        let folded = stitchwort_core::value::eval(g, &[], &call).unwrap();
        assert!(matches!(&folded, Value::Neutral(Head::Def(f), _) if *f == two));
        g.store.solve_meta(m, folded);
        let read = reread_sum(g, &sum)
            .unwrap()
            .expect("read once `?m` is solved");
        let (k, base) = native::view(g, &read).unwrap();
        assert_eq!(k, BigUint::from(2u32));
        let expected = nat_add::call(add, Value::var_unmarked(0), Value::var_unmarked(1));
        assert!(stitchwort_core::value::conv(g, 2, &base.expect("x + y"), &expected).unwrap());
        undo_since(g, trail);
        assert!(reread_sum(g, &sum).unwrap().is_none());
    });
}

/// `k * ?m` stays the call, however large `k` is, and is the number, or the
/// product, that it is once `?m` is solved: compared, and read as the second
/// summand of a stuck sum (SW-9455). Against `k * t` it solves `?m := t`,
/// which is the one solution, as `k` is over 0.
#[test]
fn a_multiple_of_an_unknown_waits_for_it() {
    with_core_and_two(|e, _| {
        let g = &e.unifier();
        let def = |b: Builtin| Term::Def(g.env.registry().def(b).expect("bound"));
        let add = g.env.registry().def(Builtin::Add).expect("Nat.add");
        let number = |n: BigUint| Term::Nat(Rc::new(n));
        let term =
            |t: &Term| stitchwort_core::value::eval(g, &[Value::var_unmarked(0)], t).unwrap();
        let times = |k: &BigUint, t: Term| {
            term(&Term::app(
                Term::app(def(Builtin::Mul), number(k.clone())),
                t,
            ))
        };
        let big = BigUint::from(1u32) << 64;
        for k in [BigUint::from(3u32), big] {
            let (m, _) = meta(g, &[]);
            let product = times(&k, Term::Meta(m));
            assert!(is_folded(g, &product), "{product:?}");
            let sum = nat_add::call(add, Value::var_unmarked(0), product.clone());
            assert!(reread_sum(g, &sum).unwrap().is_none(), "stuck on ?m");
            let trail = g.store.meta_trail.borrow().len();
            // Solved by a number.
            g.store.solve_meta(m, term(&number(2u32.into())));
            let twice = term(&number(&k * 2u32));
            assert!(stitchwort_core::value::conv(g, 1, &product, &twice).unwrap());
            assert!(unify(g, 1, &product, &twice).unwrap());
            let read = reread_sum(g, &sum)
                .unwrap()
                .expect("read once it is solved");
            let (known, _) = native::view(g, &read).unwrap();
            assert_eq!(known, &k * 2u32);
            undo_since(g, trail);
            // Solved by comparing it with another product, by an unknown that
            // may mention the variable.
            let (m, unknown) = meta(g, &[0]);
            let product = times(&k, Term::app(Term::Meta(m), Term::Var(0)));
            let other = times(&k, Term::Var(0));
            assert!(unify(g, 1, &product, &other).unwrap());
            assert!(stitchwort_core::value::conv(g, 1, &unknown, &Value::var_unmarked(0)).unwrap());
        }
    });
}

/// A stuck unfolding is made again once its unknown is solved, with nothing
/// taken back between (SW-8755): in `x + count ?b`, `count ?b` has been unfolded,
/// and was stuck, before `?b` is solved.
#[test]
fn a_sum_is_read_through_an_unfolding_stuck_before_its_unknown_was_solved() {
    with_core_and_two(|e, _| {
        let g = &e.unifier();
        g.machine.glue.set(true);
        let def = |name: &str| Term::Def(e.lookup_def(name).expect("defined"));
        let term = |t: &Term| stitchwort_core::value::eval(g, &[], t).unwrap();
        let add = g.env.registry().def(Builtin::Add).expect("Nat.add");
        let (b, _) = meta(g, &[]);
        let count = term(&Term::app(def("count"), Term::Meta(b)));
        let sum = nat_add::call(add, Value::var_unmarked(0), count);
        let _memo = Scoped::set(&g.attempt.call_memo, Some(CallMemo::default()));
        assert!(reread_sum(g, &sum).unwrap().is_none());
        g.store.solve_meta(b, term(&def("yes")));
        assert!(reread_sum(g, &sum).unwrap().is_some());
    });
}

/// `test` given `pick ?b 3` against `3`, stuck on `?b`, with `?b` itself and
/// `True`, while solving from arguments and one outermost comparison's record
/// is kept.
fn with_a_stuck_pair(
    test: impl FnOnce(&Unifier<'_>, (Value, Value), (usize, Value), Value) + Send + 'static,
) {
    let text = "def pick: (b: Bool) → (n: Nat) → Nat
  | True, n => n
  | False, _ => 0

def yes: Bool := True
";
    with_core_and(text, |e| {
        let g = &e.unifier();
        let term = |t: &Term| stitchwort_core::value::eval(g, &[], t).unwrap();
        let three = Term::Nat(Rc::new(BigUint::from(3u32)));
        let (m, unknown) = meta(g, &[]);
        let pick = Term::Def(e.lookup_def("pick").expect("pick"));
        let call = Term::app(Term::app(pick, Term::Meta(m)), three.clone());
        let yes = Term::Def(e.lookup_def("yes").expect("yes"));
        let yes = force(g, term(&yes)).unwrap();
        let _solving = ScopedCell::set(&g.attempt.solving_arguments, true);
        let _memo = Scoped::set(&g.attempt.call_memo, Some(CallMemo::default()));
        test(g, (term(&call), term(&three)), (m, unknown), yes);
    });
}

/// What `Attempt::lossy` notes, and what it doesn't: `pick ?b ?n` against
/// `pick ?b 3` is solved from the arguments by either comparison, and only the
/// plain one notes it (SW-8813).
#[test]
fn only_a_plain_comparison_notes_what_it_solves_from_arguments() {
    let text = "def pick: (b: Bool) → (n: Nat) → Nat
  | True, n => n
  | False, _ => 0
";
    with_core_and(text, |e| {
        let g = &e.unifier();
        g.machine.glue.set(true);
        let (b, _) = meta(g, &[]);
        let (n, _) = meta(g, &[]);
        let pick = Term::Def(e.lookup_def("pick").expect("pick"));
        let call = |n: Term| {
            let call = Term::app(Term::app(pick.clone(), Term::Meta(b)), n);
            stitchwort_core::value::eval(g, &[], &call).unwrap()
        };
        let (unknown, three) = (
            call(Term::Meta(n)),
            call(Term::Nat(Rc::new(BigUint::from(3u32)))),
        );
        for plain in [true, false] {
            let trail = g.store.meta_trail.borrow().len();
            let same = match plain {
                true => unify(g, 0, &unknown, &three),
                false => unify_solving_arguments(g, 0, &unknown, &three),
            };
            assert!(same.unwrap());
            assert!(g.meta_solution(n).is_some());
            assert_eq!(solved_lossily(g, n), plain);
            undo_since(g, trail);
        }
    });
}

/// How many pairs are recorded as failing as the last of their run.
fn recorded(g: &Unifier<'_>) -> usize {
    let memo = g.attempt.call_memo.borrow();
    memo.as_ref().map_or(0, CallMemo::last_recorded)
}

/// A pair known to fail as the last of its run is compared again once the
/// unknown it is stuck on is solved, and is known again when that is undone
/// (SW-8596).
#[test]
fn a_last_pair_known_to_fail_is_compared_again_once_its_unknown_is_solved() {
    with_a_stuck_pair(|g, (a, b), (m, _), yes| {
        let compare = || run_undone(g, Task::Values(0, a.clone(), b.clone())).unwrap();
        assert!(!compare());
        let once = recorded(g);
        assert!(once > 0, "the pair isn't recorded");
        assert!(!compare());
        assert_eq!(recorded(g), once, "the pair was compared again");
        let trail = g.store.meta_trail.borrow().len();
        g.store.solve_meta(m, yes);
        assert!(compare());
        undo_since(g, trail);
        assert!(!compare());
        assert_eq!(recorded(g), once, "the pair was compared again");
    });
}

/// A pair that fails on its own is still compared where another part of its
/// run solves the unknown it is stuck on (SW-8596).
#[test]
fn a_last_pair_known_to_fail_may_be_equal_beside_another() {
    with_a_stuck_pair(|g, (a, b), (_, unknown), yes| {
        assert!(!run_undone(g, Task::Values(0, a.clone(), b.clone())).unwrap());
        assert!(recorded(g) > 0, "the pair isn't recorded");
        // Taken from the end: the stuck pair first, then the unknown.
        let both = vec![Task::Values(0, unknown, yes), Task::Values(0, a, b)];
        assert!(run_tasks(g, both, true).unwrap());
    });
}

/// Nothing is recorded while something was solved since solutions were last
/// taken back: a call's unfolding kept from before may be stuck where one
/// made now isn't (SW-8596).
#[test]
fn a_last_pair_is_recorded_only_where_kept_unfoldings_are_new() {
    with_a_stuck_pair(|g, (a, b), _, yes| {
        let (other, _) = meta(g, &[]);
        let trail = g.store.meta_trail.borrow().len();
        g.store.solve_meta(other, yes);
        assert!(!run_undone(g, Task::Values(0, a.clone(), b.clone())).unwrap());
        assert_eq!(recorded(g), 0);
        undo_since(g, trail);
        assert!(!run_undone(g, Task::Values(0, a, b)).unwrap());
        assert!(recorded(g) > 0);
    });
}

/// `test` given `past 40 3 n`, with `n` variable 0 of one: a call that steps
/// at once and squares a number at each of 40 levels, under a test on `n`, so
/// that computing it heads for 3^(2^40) in a few hundred steps and nodes.
pub(crate) fn with_a_huge_call(test: impl FnOnce(&Elaborator, DefId, Value) + Send + 'static) {
    let text = "def past: (fuel: Nat) → (b: Nat) → (n: Nat) → Nat
  | Zero, b, _ => b
  | Succ fuel, b, n => if b ≤ n then past fuel (b * b) n else b
";
    with_core_and(text, |e| {
        let g = &e.unifier();
        g.machine.glue.set(true);
        let past = e.lookup_def("past").expect("past");
        let nat = |n: u32| Term::Nat(Rc::new(BigUint::from(n)));
        let call = [nat(40), nat(3), Term::Var(0)]
            .into_iter()
            .fold(Term::Def(past), Term::app);
        let call = stitchwort_core::value::eval(g, &[Value::var_unmarked(0)], &call).unwrap();
        assert!(matches!(&call, Value::Call(id, ..) if *id == past));
        test(e, past, call);
    });
}

/// More words of big-number work than anything bounded does with
/// [`with_a_huge_call`]'s call, but under a second's, on numbers under a
/// megabyte: a test that computes the call without a bound fails here,
/// before it takes memory.
pub(crate) const HUGE_CALL_WORDS: u64 = 8_000_000_000;

/// A solution is written with the huge call as the call, not computed
/// (SW-7631).
#[test]
fn a_solution_is_not_computed_to_a_huge_number() {
    with_a_huge_call(|e, past, call| {
        let g = &e.unifier();
        let (m, unknown) = meta(g, &[0]);
        let budget = &g.machine.budget;
        let solved = budget.limited_words(HUGE_CALL_WORDS, || unify(g, 1, &unknown, &call));
        assert_eq!(solved, Ok(Some(true)), "it computed the number");
        let solution = g.meta_solution(m).unwrap();
        let applied = stitchwort_core::value::apply(g, solution, Value::var_unmarked(0));
        assert!(matches!(applied, Ok(Value::Call(id, ..)) if id == past));
    });
}

/// A goal is printed without computing a huge number, also once it has been
/// forced, which leaves no call to print (SW-7639).
#[test]
fn a_goal_is_not_computed_to_a_huge_number_to_print() {
    with_a_huge_call(|e, _, call| {
        let g = &e.unifier();
        let budget = &g.machine.budget;
        let show = |value: &Value| {
            let shown = || {
                let shown =
                    stitchwort_core::pretty::value_for_goal(g, e, &["n".into()], &[], value);
                budget.number_words(|| 1).map(|()| shown)
            };
            let shown: Result<_> = budget.limited_words(HUGE_CALL_WORDS, shown);
            shown.unwrap().expect("it computed the number")
        };
        assert_eq!(show(&call), "past 40 3 n");
        for glue in [true, false] {
            g.machine.glue.set(glue);
            show(&stitchwort_core::value::force(g, call.clone()).unwrap());
        }
    });
}
