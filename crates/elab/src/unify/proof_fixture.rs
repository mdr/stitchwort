use std::rc::Rc;

use stitchwort_core::check::{self, CtorDecl};
use stitchwort_core::{DataId, DefId, Icit, Kernel, ProofMark, Sort, Term};
use stitchwort_syntax::{SourceMap, Span};

/// - `N: Type = Z | S (n: N)`
/// - `Q: Prop = MkQ (n: N)`, a proposition with a data field
/// - `Box (a: Prop): Type = MkBox (x: a)`, a proof field
/// - `T: Type = MkT (h: Q) (n: N)`, a proof field before data
/// - `T2: Type = MkT2 (h: N) (n: N)`, `T` with both fields data
/// - `pick (n: N) (b: Box Q): Q`, which unboxes at `Z`: `match n with
///   | Z => (match b with | MkBox x => x) | S m => MkQ m`
/// - `pick2 (n: N) (b: Box Q): Q`, which unboxes at `S Z` instead
/// - `ignores (n: N) (k: N) (h: Q): N := n`, which never reads `h`
pub(crate) struct Proofs {
    pub(crate) n: DataId,
    pub(crate) q: DataId,
    pub(crate) boxed: DataId,
    pub(crate) t: DataId,
    pub(crate) t2: DataId,
    pub(crate) pick: DefId,
    pub(crate) pick2: DefId,
    pub(crate) ignores: DefId,
}

fn span() -> Span {
    Span::point(SourceMap::new().add("proofs", ""), 0)
}

pub(crate) fn data(g: &mut Kernel, name: &str, params: Vec<(&str, Term)>, sort: Sort) -> DataId {
    let params = params.into_iter().map(|(x, t)| (x.into(), t)).collect();
    check::declare_data(g, name.into(), name.into(), params, sort, span()).expect(name)
}

pub(crate) fn ctor(name: &str, fields: Vec<(&str, Term)>) -> CtorDecl {
    CtorDecl {
        name: name.into(),
        fields: fields
            .into_iter()
            .map(|(x, t)| (x.into(), t, span()))
            .collect(),
        result: Vec::new(),
        implicit: Vec::new(),
        braced: false,
    }
}

fn case(ix: usize, d: DataId, branches: Vec<(Vec<&str>, Term)>) -> Term {
    Term::Case(
        ix,
        d,
        branches
            .into_iter()
            .map(|(names, body)| stitchwort_core::term::Branch {
                names: names.into_iter().map(Into::into).collect(),
                body: Some(Rc::new(body)),
            })
            .collect(),
    )
}

pub(crate) fn build(g: &mut Kernel) -> Proofs {
    let n = data(g, "N", vec![], Sort::Type(0));
    let n_ty = Term::data(n, vec![]);
    check::define_ctors(
        g,
        n,
        vec![ctor("Z", vec![]), ctor("S", vec![("n", n_ty.clone())])],
    )
    .expect("N");
    let q = data(g, "Q", vec![], Sort::Prop);
    let q_ty = Term::data(q, vec![]);
    check::define_ctors(g, q, vec![ctor("MkQ", vec![("n", n_ty.clone())])]).expect("Q");
    let boxed = data(g, "Box", vec![("a", Term::Sort(Sort::Prop))], Sort::Type(0));
    check::define_ctors(g, boxed, vec![ctor("MkBox", vec![("x", Term::Var(0))])]).expect("Box");
    let t = data(g, "T", vec![], Sort::Type(0));
    let fields = vec![("h", q_ty.clone()), ("n", n_ty.clone())];
    check::define_ctors(g, t, vec![ctor("MkT", fields)]).expect("T");
    let t2 = data(g, "T2", vec![], Sort::Type(0));
    let fields = vec![("h", n_ty.clone()), ("n", n_ty.clone())];
    check::define_ctors(g, t2, vec![ctor("MkT2", fields)]).expect("T2");
    let pi = |x: &str, a: Term, b: Term| {
        Term::Pi(
            x.into(),
            Icit::Explicit,
            Rc::new(a),
            Rc::new(b),
            ProofMark::Unknown,
        )
    };
    let lam =
        |x: &str, b: Term| Term::Lam(x.into(), Icit::Explicit, Rc::new(b), ProofMark::Unknown);
    let pick_ty = pi(
        "n",
        n_ty,
        pi("b", Term::data(boxed, vec![q_ty.clone()]), q_ty.clone()),
    );
    let pick = check::declare_def(
        g,
        &"pick".into(),
        &"pick".into(),
        &pick_ty,
        false,
        false,
        span(),
    )
    .expect("pick declared");
    let body = lam(
        "n",
        lam(
            "b",
            case(
                1,
                n,
                vec![
                    (vec![], case(0, boxed, vec![(vec!["x"], Term::Var(0))])),
                    (vec!["m"], Term::ctor(q, 0, vec![Term::Var(0)])),
                ],
            ),
        ),
    );
    check::define_def(g, pick, &body).expect("pick");
    let pick2 = check::declare_def(
        g,
        &"pick2".into(),
        &"pick2".into(),
        &pick_ty,
        false,
        false,
        span(),
    )
    .expect("pick2 declared");
    let mq = |v| Term::ctor(q, 0, vec![v]);
    let body = lam(
        "n",
        lam(
            "b",
            case(
                1,
                n,
                vec![
                    (vec![], mq(Term::ctor(n, 0, vec![]))),
                    (
                        vec!["m"],
                        case(
                            0,
                            n,
                            vec![
                                (vec![], case(1, boxed, vec![(vec!["x"], Term::Var(0))])),
                                (vec!["k"], mq(Term::Var(0))),
                            ],
                        ),
                    ),
                ],
            ),
        ),
    );
    check::define_def(g, pick2, &body).expect("pick2");
    let n_ty = Term::data(n, vec![]);
    let ignores_ty = pi(
        "n",
        n_ty.clone(),
        pi("k", n_ty.clone(), pi("h", q_ty.clone(), n_ty)),
    );
    let ignores = check::declare_def(
        g,
        &"ignores".into(),
        &"ignores".into(),
        &ignores_ty,
        false,
        false,
        span(),
    )
    .expect("ignores declared");
    let body = lam("n", lam("k", lam("h", Term::Var(2))));
    check::define_def(g, ignores, &body).expect("ignores");
    Proofs {
        n,
        q,
        boxed,
        t,
        t2,
        pick,
        pick2,
        ignores,
    }
}
