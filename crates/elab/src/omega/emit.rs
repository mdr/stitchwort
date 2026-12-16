//! Emitting the proof term from a certificate (§6.8) and checking it the way the kernel will.

use super::*;

/// The input rows (flattened fact rows) a certificate uses, the facts whose
/// cases it splits on, and the atoms its steps name.
pub(super) fn used_inputs(
    cert: &Cert,
    out: &mut BTreeSet<usize>,
    split_facts: &mut BTreeSet<usize>,
    atoms: &mut BTreeSet<usize>,
) {
    match cert {
        Cert::Close(_) => {}
        Cert::Cases(f, left, right) => {
            split_facts.insert(*f);
            used_inputs(left, out, split_facts, atoms);
            used_inputs(right, out, split_facts, atoms);
        }
        Cert::Then(step, rest) => {
            match step {
                Step::Input(i) => {
                    out.insert(*i);
                }
                Step::NatNonneg(i) => {
                    atoms.insert(*i);
                }
                _ => {}
            }
            used_inputs(rest, out, split_facts, atoms);
        }
        Cert::Split(l, left, right) => {
            atoms.extend(
                l.a.iter()
                    .enumerate()
                    .filter(|(_, x)| **x != 0)
                    .map(|(j, _)| j),
            );
            used_inputs(left, out, split_facts, atoms);
            used_inputs(right, out, split_facts, atoms);
        }
    }
}

/// How the used atoms are renumbered: each atom's new number among the used
/// atoms of its sort (`Nat` or `Int`), and how many of each there are.
pub(super) struct AtomMap {
    pub(super) new: Vec<Option<usize>>,
    pub(super) int: Vec<bool>,
    pub(super) nats: usize,
    pub(super) ints: usize,
}

/// The certificate as a term, with inputs and atoms renumbered.
pub(super) fn cert_term(
    lib: &Lib,
    cert: &Cert,
    inputs: &[Option<usize>],
    facts: &[Option<usize>],
    atoms: &AtomMap,
) -> Term {
    let sub = |c: &Cert| cert_term(lib, c, inputs, facts, atoms);
    match cert {
        Cert::Close(r) => lib.ctor(lib.close, vec![nat_term(*r as u64)]),
        Cert::Cases(f, left, right) => lib.ctor(
            lib.cases,
            vec![
                nat_term(facts[*f].expect("a used fact") as u64),
                sub(left),
                sub(right),
            ],
        ),
        Cert::Then(step, rest) => {
            let step = match step {
                Step::Input(i) => lib.ctor(
                    lib.input,
                    vec![nat_term(inputs[*i].expect("a used input") as u64)],
                ),
                Step::NegGoal => lib.ctor(lib.neg_goal, Vec::new()),
                Step::NatNonneg(i) => lib.ctor(
                    lib.nat_nonneg,
                    vec![nat_term(atoms.new[*i].expect("a used atom") as u64)],
                ),
                Step::Combine(terms) => {
                    let pairs = terms
                        .iter()
                        .map(|&(k, r)| {
                            lib.ctor(
                                lib.mk_pair,
                                vec![nat_term(k.unsigned_abs()), nat_term(r as u64)],
                            )
                        })
                        .collect();
                    lib.ctor(lib.combine, vec![lib.list(pairs)])
                }
                Step::Divide(r, d) => lib.ctor(
                    lib.divide,
                    vec![nat_term(*r as u64), nat_term(d.unsigned_abs())],
                ),
            };
            lib.ctor(lib.then, vec![step, sub(rest)])
        }
        Cert::Split(l, left, right) => {
            let mut nats = vec![0i128; atoms.nats];
            let mut ints = vec![0i128; atoms.ints];
            for (j, &x) in l.a.iter().enumerate() {
                if x != 0 {
                    let new = atoms.new[j].expect("a used atom");
                    if atoms.int[j] {
                        ints[new] = x;
                    } else {
                        nats[new] = x;
                    }
                }
            }
            let coeffs = |mut v: Vec<i128>| {
                while v.last() == Some(&0) {
                    v.pop();
                }
                lib.list(v.into_iter().map(|x| lib.int(x)).collect())
            };
            let row = lib.ctor(lib.mk_row, vec![lib.int(l.c), coeffs(nats), coeffs(ints)]);
            lib.ctor(lib.split, vec![row, sub(left), sub(right)])
        }
    }
}

/// Writes the proof: only the facts and atoms the certificates use,
/// renumbered; then checks it as the kernel will.
#[allow(clippy::too_many_arguments)]
pub(super) fn emit(
    cx: &mut Ctx,
    lib: &Lib,
    goal: &Goal,
    expected: &Value,
    sides: Option<Sides>,
    quoted: &[Quoted],
    fact_of_row: &[(usize, usize)],
    quoter: &Quoter,
    certs: &[Cert],
    span: Span,
) -> Result<Term> {
    let mut inputs: BTreeSet<usize> = BTreeSet::new();
    let mut split_facts: BTreeSet<usize> = BTreeSet::new();
    let mut atoms: BTreeSet<usize> = BTreeSet::new();
    for cert in certs {
        used_inputs(cert, &mut inputs, &mut split_facts, &mut atoms);
    }
    let mut used_facts: BTreeSet<usize> = inputs.iter().map(|&i| fact_of_row[i].0).collect();
    used_facts.extend(split_facts);
    if let Some(sides) = &sides {
        sides.atoms(&mut atoms);
    }
    for &f in &used_facts {
        quoted[f].atoms(&mut atoms);
    }
    let mut atom_map = AtomMap {
        new: vec![None; quoter.atoms.len()],
        int: quoter.atoms.iter().map(|a| a.int).collect(),
        nats: 0,
        ints: 0,
    };
    let (mut nat_atoms, mut int_atoms) = (Vec::new(), Vec::new());
    for &old in &atoms {
        let atom = &quoter.atoms[old];
        if atom.int {
            atom_map.new[old] = Some(atom_map.ints);
            atom_map.ints += 1;
            int_atoms.push(atom.written.clone());
        } else {
            atom_map.new[old] = Some(atom_map.nats);
            atom_map.nats += 1;
            nat_atoms.push(atom.written.clone());
        }
    }
    let map = &atom_map.new;
    // Each kept fact's first row number, in the kept facts' order.
    let mut first_row: Vec<Option<usize>> = vec![None; quoted.len()];
    let mut fact_map: Vec<Option<usize>> = vec![None; quoted.len()];
    let mut next = 0;
    for (k, &f) in used_facts.iter().enumerate() {
        first_row[f] = Some(next);
        fact_map[f] = Some(k);
        next += quoted[f].row_count();
    }
    let input_map: Vec<Option<usize>> = fact_of_row
        .iter()
        .map(|&(f, offset)| first_row[f].map(|r| r + offset))
        .collect();
    let env = lib.ctor(lib.mk_env, vec![lib.list(nat_atoms), lib.list(int_atoms)]);
    let fact_terms: Vec<Term> = used_facts
        .iter()
        .map(|&f| quoted[f].term(lib, map))
        .collect();
    let facts = lib.list(fact_terms.clone());
    let mut proofs = Term::ctor(lib.unit, 0, Vec::new());
    for &f in used_facts.iter().rev() {
        proofs = Term::ctor(lib.and, 0, vec![quoted[f].fact.proof.clone(), proofs]);
    }
    let cert_terms: Vec<Term> = certs
        .iter()
        .map(|c| cert_term(lib, c, &input_map, &fact_map, &atom_map))
        .collect();
    let nat_sides =
        |a: &NTerm, b: &NTerm| vec![a.renumber(map).term(lib), b.renumber(map).term(lib)];
    let int_sides =
        |a: &ITerm, b: &ITerm| vec![a.renumber(map).term(lib), b.renumber(map).term(lib)];
    // The goals the certificates refute, and for an equation the theorem
    // that puts the two together with its sides.
    let (goals, equation) = match (goal, &sides) {
        (Goal::Eq(..), Some(Sides::Nat(a, b))) => (
            vec![
                lib.ctor(lib.gle, nat_sides(a, b)),
                lib.ctor(lib.gle, nat_sides(b, a)),
            ],
            Some((lib.prove_eq, nat_sides(a, b))),
        ),
        (Goal::IEq(..), Some(Sides::Int(a, b))) => (
            vec![
                lib.ctor(lib.gile, int_sides(a, b)),
                lib.ctor(lib.gile, int_sides(b, a)),
            ],
            Some((lib.prove_int_eq, int_sides(a, b))),
        ),
        (_, Some(Sides::Nat(a, b))) => (vec![lib.ctor(lib.gle, nat_sides(a, b))], None),
        (_, Some(Sides::Int(a, b))) => {
            let which = match goal {
                Goal::ILt(..) => lib.gilt,
                Goal::INotLe(..) => lib.ginotle,
                Goal::INotLt(..) => lib.ginotlt,
                _ => lib.gile,
            };
            (vec![lib.ctor(which, int_sides(a, b))], None)
        }
        (_, None) => (vec![lib.ctor(lib.gvoid, Vec::new())], None),
    };
    let term = match &equation {
        Some((which, ab)) => {
            let mut args = vec![env.clone(), facts.clone()];
            args.extend(ab.iter().cloned());
            args.extend([
                cert_terms[0].clone(),
                cert_terms[1].clone(),
                Term::Refl,
                Term::Refl,
                proofs,
            ]);
            apps(Term::Def(*which), args)
        }
        None => apps(
            Term::Def(lib.prove),
            vec![
                env.clone(),
                facts.clone(),
                goals[0].clone(),
                cert_terms[0].clone(),
                Term::Refl,
                proofs,
            ],
        ),
    };
    // The pre-check: the checker accepts, each fact's meaning is its proof's
    // type, and the whole proves the goal.
    for (g, c) in goals.iter().zip(&cert_terms) {
        let ok = cx.eval(&apps(
            Term::Def(lib.check),
            vec![facts.clone(), g.clone(), c.clone()],
        ))?;
        if !is_ctor(cx, &ok, lib.tru)? {
            return Err(internal(
                span,
                "`Std.Omega.check` refuses the certificate".into(),
            ));
        }
    }
    for (&f, t) in used_facts.iter().zip(&fact_terms) {
        let meaning = cx.eval(&apps(
            Term::Def(lib.fact_holds),
            vec![env.clone(), t.clone()],
        ))?;
        let prop = &quoted[f].fact.prop;
        if !means(cx, &meaning, prop)? {
            return Err(internal(
                span,
                format!(
                    "the fact from `{}` is quoted as `{}`, which isn't its type `{}`",
                    quoted[f].fact.origin,
                    cx.show(&meaning),
                    cx.show(&quoted[f].fact.prop)
                ),
            ));
        }
    }
    let proved = match equation {
        Some((which, ab)) => {
            let mut args = vec![env.clone(), facts.clone()];
            args.extend(ab);
            lemma_result(cx, which, &args, 5)?
        }
        None => lemma_result(
            cx,
            lib.prove,
            &[env.clone(), facts.clone(), goals[0].clone()],
            3,
        )?,
    };
    if !means(cx, &proved, expected)? {
        return Err(internal(
            span,
            format!(
                "the quoted goal means `{}`, not the goal `{}`",
                cx.show(&proved),
                cx.show(expected)
            ),
        ));
    }
    Ok(term)
}

/// Whether `quoted`, what a quoted fact or goal computes to, is the
/// proposition `prop` it was quoted from, as the kernel will compare them.
///
/// Unification is tried first, since it also solves an unknown left in
/// either. But two atoms found the same by conversion ([`same_atom`]) are
/// written once, as the first, and conversion has a rule unification
/// lacks: two calls stuck on a `case` are equal when their case trees are,
/// whatever arguments the trees ignore (`Bool.ifThenElse.time c t f …`
/// for two different `t`s, SW-5780). So what unification refuses is
/// compared by conversion before the proof is called wrong.
pub(super) fn means(cx: &Ctx, quoted: &Value, prop: &Value) -> Result<bool> {
    // A type stuck on an unknown solved since (`?1 x`, in a field projection,
    // say) computes once read again.
    Ok(cx.unify(quoted, prop)?
        || cx.unify(quoted, &cx.eval(&cx.quote_folded(prop)?)?)?
        || cx.conv_now(quoted, prop)?)
}

/// `Bool.orLeft` or `Bool.orRight` applied to the two sides, which are
/// implicit, and the proof of the side that holds.
pub(super) fn or_intro(lemma: DefId, sides: Vec<Term>, proof: Term) -> Term {
    let applied = sides.into_iter().fold(Term::Def(lemma), |f, side| {
        Term::app_icit(f, side, Icit::Implicit)
    });
    Term::app(applied, proof)
}

/// The type `which` proves once given `args` and then `rest` more
/// arguments its result doesn't depend on.
pub(super) fn lemma_result(cx: &Ctx, which: DefId, args: &[Term], rest: usize) -> Result<Value> {
    let g = cx.g();
    let mut ty = g.def(which).ty_value().clone();
    for arg in args {
        let Value::Pi(_, _, _, cod, _) = force(&g, ty)? else {
            return Err(internal(
                cx.span,
                "`Std.Omega.prove` has fewer parameters than expected".into(),
            ));
        };
        ty = cod.apply(&g, cx.eval(arg)?)?;
    }
    // The certificates and proofs: the result doesn't depend on them.
    let mut remaining = rest;
    while remaining > 0 {
        let Value::Pi(_, _, dom, cod, _) = force(&g, ty)? else {
            return Err(internal(
                cx.span,
                "`Std.Omega.prove` has fewer parameters than expected".into(),
            ));
        };
        ty = cod.apply(&g, cx.fresh_var(&dom))?;
        remaining -= 1;
    }
    Ok(ty)
}
