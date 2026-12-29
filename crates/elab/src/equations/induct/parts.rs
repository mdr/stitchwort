//! The induction hypothesis of a call on a part that a lifted `match`
//! binds (SW-4298): `g s` in `| [a, ..r] => 1 + (match r with | [] => 0 |
//! [c, ..s] => g s)`, whose hypothesis is `(c: Nat) → (s: List Nat) → r =
//! [c, ..s] → motive s (g s)`.
//!
//! `f.induct`'s own call under those binders, `(c s e) => f.induct … s`,
//! proves it, but there `s` is a lambda's variable, which the termination
//! check relates to nothing. So the hypothesis is proved by a theorem of
//! its own, `f.induct.%partN`, that takes what is in scope at the case and
//! the hypothesis's binders, and is defined together with `f.induct`. Its
//! case tree splits `r` itself, as `f`'s `match` does: below `[c', ..s']`
//! it calls `f.induct` on `s'`, a part of `r`, and carries that to `s` along
//! `e: [c', ..s'] = [c, ..s]` by `J`, with `s` read off the equation's side
//! by the hidden projections `%fieldN`; below any other constructor `e` is
//! refuted by a hidden definition that tells the two apart (`%apartN`).
//! With several splits (`[c, d, ..t]`), each splits the field the one before
//! it bound, and the proof is carried along the premises in turn.
//!
//! The kernel checks the theorems, and that they terminate, as any group.

use super::*;

/// A premise `x = C fields` of an induction hypothesis, whose `x` is a
/// variable of the case or a field of an earlier one's `C`: the split its
/// proof makes. Levels are those of the proof's context.
struct Part {
    /// `x`.
    var: usize,
    data: DataId,
    ctor: usize,
    /// The arguments of `x`'s type, at the level of the premise.
    args: Vec<Term>,
    /// The hypothesis's variables for `C`'s fields.
    fields: std::ops::Range<usize>,
    premise: usize,
    /// Where `x` is a field of an earlier part's `C`: that part, and which.
    parent: Option<(usize, usize)>,
}

/// A place in the proof's case tree.
#[derive(Clone)]
struct At {
    depth: usize,
    /// What each part split so far is here: its constructor, and the level
    /// of its first field.
    split: Vec<(usize, usize)>,
}

/// The proof of one induction hypothesis.
struct Proof<'a> {
    parts: &'a [Part],
    /// The levels of the theorem's own parameters.
    base: usize,
}

impl Proof<'_> {
    /// The part that splits the variable at level `l`.
    fn part_of(&self, l: usize) -> Option<usize> {
        self.parts.iter().position(|p| p.var == l)
    }

    /// The part whose constructor's field the variable at level `l` is, and
    /// which field.
    fn field(&self, l: usize) -> Option<(usize, usize)> {
        (self.parts.iter().enumerate())
            .find_map(|(i, p)| p.fields.contains(&l).then(|| (i, l - p.fields.start)))
    }

    /// The variable at level `l` as the splits have it at `at`: a field of
    /// a premise is the split's own, and a variable split is its
    /// constructor.
    ///
    /// Depth: one frame for each part inside another, as deep as the
    /// alternative's pattern.
    fn split(&self, at: &At, l: usize, to: usize) -> Term {
        if let Some(i) = self.part_of(l)
            && let Some(&(ctor, first)) = at.split.get(i)
        {
            let p = &self.parts[i];
            let m = if i + 1 == at.split.len() {
                at.depth - first
            } else {
                p.fields.len()
            };
            return Term::ctor(
                p.data,
                ctor,
                (0..m)
                    .map(|f| {
                        if ctor == p.ctor {
                            self.split(at, p.fields.start + f, to)
                        } else {
                            Term::Var(to - 1 - (first + f))
                        }
                    })
                    .collect(),
            );
        }
        match self.field(l) {
            Some((i, f)) if i < at.split.len() => Term::Var(to - 1 - (at.split[i].1 + f)),
            _ => Term::Var(to - 1 - l),
        }
    }
}

impl Elaborator {
    /// The proof of the induction hypothesis `ih` of `case` as a theorem
    /// `f.induct.%part{n}` over `params` (the fixed parameters, the motive
    /// and the cases), the case's variables and the hypothesis's: declared,
    /// with its body, which calls `f.induct` (`id`). `None` where the call's
    /// arguments mention no variable a premise's constructor binds, or the
    /// premises aren't about variables: `f.induct`'s own call is the proof.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn induct_part(
        &mut self,
        d: &Def,
        lay: &Layout,
        id: DefId,
        params: &[Binder],
        case: &Case,
        ih: &Ih,
        n: usize,
        splits: &mut Splits,
    ) -> R<Option<(DefId, Term)>> {
        let start = params.len();
        let place = Placed::new(lay, case, start);
        let at_case = start + place.kept;
        let k = ih.under.len();
        let base = at_case + k;
        let (binders, goal, parts) = {
            let g = &self.ev();
            let mut binders: Vec<Binder> = (params.iter())
                .map(|b| Binder {
                    name: b.name.clone(),
                    icit: b.icit,
                    ty: b.ty.clone(),
                })
                .collect();
            binders.extend(place.binders(g, case)?);
            binders.extend(place.under(g, ih, at_case)?);
            let goal = self.induct_ih_goal(d, lay, &place, ih, base)?;
            let parts = parts(g, &binders, at_case);
            let wanted = parts
                .iter()
                .any(|p| p.fields.clone().any(|l| goal.mentions(base - 1 - l)));
            if !wanted {
                return Ok(None);
            }
            (binders, goal, parts)
        };
        let name: Name = format!("{}.induct.%part{n}", d.display).into();
        let part = kernel::declare_def(
            &mut self.kernel,
            &self.tables,
            &self.unit,
            &name,
            &pis(&binders, goal.clone()),
            true,
            false,
            d.rows[case.row].span,
        )?;
        // `f.induct`'s call, the arguments in the theorem's context.
        let mut call = Term::Def(id);
        for (l, b) in params.iter().enumerate() {
            call = Term::app_icit(call, Term::Var(base - 1 - l), b.icit);
        }
        let g = &self.ev();
        for i in 0..d.binders.len() {
            if matches!(lay.roles[i], Role::Other(_)) {
                let arg = place.term(g, &ih.args[i].0, case.binders.len() + k, base)?;
                call = Term::app_icit(call, arg, ih.args[i].1);
            }
        }
        let proof = Proof {
            parts: &parts,
            base,
        };
        let root = At {
            depth: base,
            split: Vec::new(),
        };
        let tree = self.induct_part_tree(d, &proof, root, &goal, &call, splits)?;
        let names: Vec<(Name, Icit)> = binders.iter().map(|b| (b.name.clone(), b.icit)).collect();
        Ok(Some((part, lams(&names, tree))))
    }

    /// `motive args… (f args…)` for `ih`, at `depth` (the case's variables
    /// at `place`, then the hypothesis's own).
    pub(super) fn induct_ih_goal(
        &self,
        d: &Def,
        lay: &Layout,
        place: &Placed,
        ih: &Ih,
        depth: usize,
    ) -> R<Term> {
        let g = &self.ev();
        let from = place.of + ih.under.len();
        self.induct_motive_at(
            d,
            lay,
            depth,
            &|i, depth| place.term(g, &ih.args[i].0, from, depth),
            &|depth| {
                let mut call = Term::Def(d.f);
                for (a, icit) in &ih.args {
                    call = Term::app_icit(call, place.term(g, a, from, depth)?, *icit);
                }
                Ok(call)
            },
        )
    }

    /// The case tree from `at` on: the next part's split, or below them all
    /// the call, carried to `goal`.
    ///
    /// Depth: one frame for each part, a constructor of the alternative's
    /// pattern.
    fn induct_part_tree(
        &mut self,
        d: &Def,
        proof: &Proof,
        at: At,
        goal: &Term,
        call: &Term,
        splits: &mut Splits,
    ) -> R<Term> {
        let i = at.split.len();
        let Some(part) = proof.parts.get(i) else {
            let done = self.induct_part_read(d, proof, &at, call, None, at.depth, splits)?;
            return self.induct_part_carry(d, proof, &at, done, 0..i, goal, splits);
        };
        let Term::Var(ix) = proof.split(&at, part.var, at.depth) else {
            return skip("a lifted `match`'s part is split twice");
        };
        let ctors: Vec<Vec<Name>> = (self.ev().data(part.data).ctors().iter())
            .map(|c| c.fields.iter().map(|(x, _)| x.clone()).collect())
            .collect();
        let mut branches = Vec::new();
        for (c, names) in ctors.into_iter().enumerate() {
            let mut below = at.clone();
            below.split.push((c, at.depth));
            below.depth += names.len();
            let body = if c == part.ctor {
                self.induct_part_tree(d, proof, below, goal, call, splits)?
            } else {
                self.induct_part_clash(d, proof, &below, c, goal, splits)?
            };
            branches.push(Branch {
                names,
                body: Some(Rc::new(body)),
            });
        }
        Ok(Term::Case(ix, part.data, branches.into()))
    }

    /// Where the last part split at `at` is constructor `c`, not its
    /// premise's: `goal`, from `Void`, got from the premises.
    fn induct_part_clash(
        &mut self,
        d: &Def,
        proof: &Proof,
        at: &At,
        c: usize,
        goal: &Term,
        splits: &mut Splits,
    ) -> R<Term> {
        let i = at.split.len() - 1;
        let part = &proof.parts[i];
        let at_ctor = Differs::Ctor(part.data, c);
        let disc = self.induct_apart(d, &mut splits.discs, part.data, &[], &at_ctor, None)?;
        let g = self.ev();
        let same = |e: &Elaborator, to: usize, x: Term| -> R<Term> {
            let mut out = Term::Def(disc);
            for a in &part.args {
                let a = a.shift(&e.ev(), to - part.premise, 0)?;
                out = Term::app_icit(out, a, Icit::Implicit);
            }
            Ok(Term::app(out, x))
        };
        let (unit, trivial) = (g.env.registry())
            .ctor(Builtin::Trivial)
            .ok_or_else(|| Stop::Skip("no `Trivial`".into()))?;
        // The premises of the parts the variable split is a field in.
        let mut on = Vec::new();
        let mut parent = part.parent;
        while let Some((up, _)) = parent {
            on.push(up);
            parent = proof.parts[up].parent;
        }
        on.reverse();
        // The constructor is told apart along the premises before the
        // split's own, which then says it is the other one.
        let trivial = Term::Ctor(unit, trivial, Vec::new());
        let here = same(self, proof.base, Term::Var(proof.base - 1 - part.var))?;
        let kept = self.induct_part_carry(d, proof, at, trivial, on, &here, splits)?;
        let void = Term::transport(
            motive(same(self, at.depth + 2, Term::Var(1))?),
            kept,
            Term::Var(at.depth - 1 - part.premise),
            ProofMark::Unknown,
        );
        let lib = self.branch_lib()?;
        let g = self.ev();
        Ok(lib.exfalso(goal.shift(&g, at.depth - proof.base, 0)?, void))
    }

    /// `term`, a proof of `goal` as the splits at `at` have its variables,
    /// carried along the premises of the parts `on`, in order, to `goal`.
    #[allow(clippy::too_many_arguments)]
    fn induct_part_carry(
        &mut self,
        d: &Def,
        proof: &Proof,
        at: &At,
        term: Term,
        on: impl IntoIterator<Item = usize>,
        goal: &Term,
        splits: &mut Splits,
    ) -> R<Term> {
        let mut term = term;
        for j in on {
            let to = at.depth + 2;
            let body = self.induct_part_read(d, proof, at, goal, Some(j), to, splits)?;
            term = Term::transport(
                motive(body),
                term,
                Term::Var(at.depth - 1 - proof.parts[j].premise),
                ProofMark::Unknown,
            );
        }
        Ok(term)
    }

    /// `t`, a term in the theorem's parameters, at `to`, part of the way
    /// along the premises: a variable the parts before `along` bind is
    /// itself, one part `along` binds is a projection of `y`, the motive's
    /// variable (the last but one at `to`), and one a later part binds is
    /// the same projections of the variable that part splits. With no
    /// `along`, each is the split's own.
    #[allow(clippy::too_many_arguments)]
    fn induct_part_read(
        &mut self,
        d: &Def,
        proof: &Proof,
        at: &At,
        t: &Term,
        along: Option<usize>,
        to: usize,
        splits: &mut Splits,
    ) -> R<Term> {
        let mut read: HashMap<usize, Term> = HashMap::default();
        for l in 0..proof.base {
            if !t.mentions(proof.base - 1 - l) {
                continue;
            }
            let seen = self.induct_part_var(d, proof, at, l, along, to, splits)?;
            read.insert(l, seen);
        }
        remap(&self.ev(), t, proof.base, to, &|l| read.get(&l).cloned())?
            .ok_or_else(|| Stop::Skip("an induction hypothesis couldn't be read".into()))
    }

    #[allow(clippy::too_many_arguments)]
    fn induct_part_var(
        &mut self,
        d: &Def,
        proof: &Proof,
        at: &At,
        l: usize,
        along: Option<usize>,
        to: usize,
        splits: &mut Splits,
    ) -> R<Term> {
        self.kernel
            .machine
            .budget
            .nesting("equation compiler")
            .map_err(Stop::from)?;
        let own = proof.split(at, l, to);
        let (Some(j), Some((i, f))) = (along, proof.field(l)) else {
            return Ok(own);
        };
        let part = &proof.parts[i];
        if i < j {
            return Ok(Term::Var(to - 1 - l));
        }
        if i >= at.split.len() {
            return skip("an induction hypothesis is read above a split it needs");
        }
        let from = if i == j {
            Term::Var(1)
        } else if part.parent.is_some() {
            self.induct_part_var(d, proof, at, part.var, along, to, splits)?
        } else {
            return Ok(own);
        };
        let g = self.ev();
        let args = (part.args.iter())
            .map(|a| Ok(a.shift(&g, to - part.premise, 0)?))
            .collect::<R<Vec<_>>>()?;
        self.induct_projection(d, splits, (part.data, part.ctor, f), &args, from, own)
    }

    /// The hidden projection `%fieldN {args} y default`, made when first
    /// needed.
    fn induct_projection(
        &mut self,
        d: &Def,
        splits: &mut Splits,
        (data, c, f): (DataId, usize, usize),
        args: &[Term],
        y: Term,
        default: Term,
    ) -> R<Term> {
        let key = format!("{data:?}.{c}.{f}");
        let id = match splits.fields.get(&key) {
            Some(id) => *id,
            None => {
                let id = self.induct_field(d, data, c, f, splits.fields.len() + 1)?;
                splits.fields.insert(key, id);
                id
            }
        };
        Ok(apps(
            Term::Def(id),
            (args.iter().map(|a| (a.clone(), Icit::Implicit)))
                .chain([(y, Icit::Explicit), (default, Icit::Explicit)]),
        ))
    }
}

/// `(y e => body)`, the motive of a `J`.
fn motive(body: Term) -> Term {
    let lam =
        |x: &str, body| Term::Lam(x.into(), Icit::Explicit, Rc::new(body), ProofMark::Unknown);
    lam("y", lam("e", body))
}

/// The premises among `binders` from level `from` on that say a variable is
/// a constructor of fields bound just before: `x = C fields`, `x` a
/// variable not split already.
fn parts(g: &Ev, binders: &[Binder], from: usize) -> Vec<Part> {
    let mut parts: Vec<Part> = Vec::new();
    for (l, b) in binders.iter().enumerate().skip(from) {
        let Term::Eq(Some(ty), x, pattern) = b.ty.strip_loc() else {
            continue;
        };
        let (Term::Data(data, args), Term::Var(x), Term::Ctor(_, ctor, fields)) =
            (ty.strip_loc(), x.strip_loc(), pattern.strip_loc())
        else {
            continue;
        };
        let var = l - 1 - x;
        let m = fields.len();
        let bound = (fields.iter().enumerate())
            .all(|(f, t)| matches!(t.strip_loc(), Term::Var(i) if *i == m - 1 - f));
        if !bound || l < from + m || parts.iter().any(|p| p.var == var) {
            continue;
        }
        // A variable of the hypothesis that no split binds stays a
        // parameter, and can be split as one.
        let parent = (parts.iter().enumerate())
            .find_map(|(i, p)| p.fields.contains(&var).then(|| (i, var - p.fields.start)));
        if !g.data(*data).indices().is_empty() {
            continue;
        }
        parts.push(Part {
            var,
            data: *data,
            ctor: *ctor,
            args: args.iter().map(|a| (**a).clone()).collect(),
            fields: l - m..l,
            premise: l,
            parent,
        });
    }
    parts
}
