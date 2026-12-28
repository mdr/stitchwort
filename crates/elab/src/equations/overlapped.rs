//! The equation of an arm an earlier one overlaps, whose right side holds a
//! `match` that isn't its last step (SW-4299):
//!
//! ```text
//! | [a, b, ..r] if a > b => g r
//! | [a, ..r] => 1 + (match a with | 0 => 0 | Succ k => g r)
//! ```
//!
//! The arm is elaborated once in each case the earlier arm's patterns leave
//! of it (`[a]`, and `[a, b, ..r1]` with `a ≤ b`), and each copy lifts a
//! helper of its own for the `match`, which takes what that case binds: the
//! one in `[a]` calls `g []`, the other `g [b, ..r1]`. No copy's right side
//! is the arm's, so the arm is elaborated once more, in its own variables
//! (`a` and `r`, as its shape was read), with the `match` lifted under the
//! equation's name, `g.eq2.%match1 a r`, and that is the right side stated.
//!
//! The proof walks the definition's tree as any equation's does. At each of
//! the arm's leaves, the leaf's body and the right side stated differ only
//! in the helpers' calls, and each such pair is equal by a hidden theorem
//! over the leaf's helper's parameters (`g.eq2.%sameN`), which splits what
//! that helper splits and has `byComputing` at every end, or where the ends
//! differ in helpers' calls themselves (a `match` inside the `match`), the
//! same proof again.
//!
//! Tried only where the equation read off a leaf was refused, so every
//! equation made without it is stated as before. The kernel checks the
//! statement and the proof.

use super::*;

/// The statement and proofs of the hidden theorems made for one equation.
struct Same {
    name: String,
    span: Span,
    made: usize,
}

impl Elaborator {
    /// Row `k`'s equation with its right side elaborated in the arm's own
    /// variables, or why there is none.
    pub(super) fn overlapped_equation(
        &mut self,
        d: &Def,
        k: usize,
        shape: &Shape,
        shapes: &[std::result::Result<Shape, String>],
        span: Span,
    ) -> R<()> {
        let row = &d.rows[k];
        let Some(rhs) = &row.rhs else {
            return skip("an arm with `()` has no right side");
        };
        if !matches!(d.kind, super::Kind::Plain)
            || row.guarded
            || row.parent.is_some()
            || d.columns.is_empty()
            || d.special.iter().any(Option::is_some)
            || !branch_paths(rhs).is_empty()
        {
            return skip("its right side isn't read again in the arm's variables");
        }
        let leaves = self.refined_leaves(d, k, shape, shapes)?;
        if leaves.len() < 2 {
            return skip("no earlier arm splits it");
        }
        let suffix = row.suffix();
        let read = self.arm_again(d, row, rhs, shape, &format!("{}.{suffix}", d.key), span)?;
        d.rhs_again.borrow_mut().insert(k, read);
        let made = self.overlapped_proof(d, k, shape, shapes, &leaves, &suffix);
        if made.is_err() {
            d.rhs_again.borrow_mut().remove(&k);
        }
        made
    }

    /// The right side `rhs` of `row` elaborated in the arm's context, its
    /// `match`es lifted as `owner`'s: a term in `shape`'s context.
    fn arm_again(
        &mut self,
        d: &Def,
        row: &Row,
        rhs: &Expr,
        shape: &Shape,
        owner: &str,
        span: Span,
    ) -> R<Term> {
        let again = || Stop::Skip("its right side couldn't be elaborated again".into());
        if !self.attempt.drafts.borrow().is_empty() {
            return Err(again());
        }
        let Probed { saved, .. } = self.probe_arm(d, row, span)?;
        if !self.attempt.drafts.borrow().is_empty() {
            self.attempt.drafts.borrow_mut().clear();
            return Err(again());
        }
        let n = d.binders.len();
        let (_, result) = split_pis(self.kernel.def(d.f).ty(), Some(n));
        let nav = self.present.nav.take();
        let context_probe = self.take_context_probe();
        let lambda_warnings = self.attempt.lambda_warnings.borrow().len();
        let branch_errors = self.attempt.branch_errors.borrow().len();
        let read = (|| -> R<Term> {
            let term = {
                let mut cx = saved.ctx(self);
                let vals: Vec<(Term, usize)> =
                    (shape.lhs.iter().map(|t| (t.clone(), shape.depth))).collect();
                let ty = instantiate(&cx.g(), &result, n, &vals, shape.depth)?;
                let ty = cx.eval(&ty)?;
                crate::check::check(&mut cx, rhs, &ty)?
            };
            let drafts = &self.attempt.drafts;
            if drafts.borrow().is_empty() || drafts.borrow().iter().any(|m| m.local.is_some()) {
                return Err(again());
            }
            if !self.lift(owner, false)?.is_empty() {
                return Err(again());
            }
            let term = self.finish(&term, shape.depth)?;
            Ok(without_lets_of(&saved.ctx(self), &term)?)
        })();
        self.present.nav = nav;
        self.restore_context_probe(context_probe);
        (self.attempt.lambda_warnings.borrow_mut()).truncate(lambda_warnings);
        (self.attempt.branch_errors.borrow_mut()).truncate(branch_errors);
        self.attempt.drafts.borrow_mut().clear();
        self.clear_metas();
        Ok(zeta(&self.ev(), &read?)?)
    }

    fn overlapped_proof(
        &mut self,
        d: &Def,
        k: usize,
        shape: &Shape,
        shapes: &[std::result::Result<Shape, String>],
        leaves: &[LeafCtx],
        suffix: &str,
    ) -> R<()> {
        let s = self.stated(d, k, shape, shapes)?;
        let Some(rhs) = &s.rhs else {
            return skip("its right side couldn't be read");
        };
        if too_large(s.rhs_size, s.arm_size) {
            return skip(too_large_why(s.rhs_size, s.arm_size));
        }
        let (base, tk) = (s.binders.len(), shape.tele.len());
        let mut same = Same {
            name: format!("{}.{suffix}", d.display),
            span: d.rows[k].span,
            made: 0,
        };
        let mut proofs = Vec::new();
        for leaf in leaves {
            // The right side stated, as this leaf has the arm's variables.
            let here = remap(&self.ev(), rhs, base, leaf.depth, &|l| {
                if l >= tk {
                    return None;
                }
                let image = leaf.images.iter().find(|(v, _)| *v == l);
                Some(match image {
                    Some((_, t)) => t.clone(),
                    None => Term::Var(leaf.depth - 1 - l),
                })
            })?
            .ok_or_else(|| Stop::Skip("its right side uses a hypothesis".into()))?;
            proofs.push(LeafProof {
                path: leaf.path.clone(),
                depth: leaf.depth,
                q: self.same_but_matches(&leaf.body, &here, leaf.depth, &mut same)?,
            });
        }
        let body = Term::Eq(None, Rc::new(s.lhs.clone()), Rc::new(rhs.clone()));
        let then = Then::PerLeaf(s.lhs.clone(), proofs);
        let tree = self.walk_proof(d, k, shape, shapes, &s.hyps, base, &body, then)?;
        let names: Vec<(Name, Icit)> = s.binders.iter().map(|(x, i, _)| (x.clone(), *i)).collect();
        let ty = pi_over(&s.binders, body);
        self.declare_equation(d, k, suffix, &ty, lams(&names, tree), &[])
    }

    /// A proof of `a = b`, two terms at `depth` that differ only in calls of
    /// lifted `match`es' helpers: each pair of calls in turn, by `J`.
    fn same_but_matches(&mut self, a: &Term, b: &Term, depth: usize, same: &mut Same) -> R<Term> {
        let mut pairs = Vec::new();
        {
            let g = &self.ev();
            differing(g, a, b, 0, &mut |x, y| {
                pairs.push((x.clone(), y.clone()));
                Ok(x.clone())
            })?;
        }
        let mut proof = Term::Refl;
        for (i, (x, y)) in pairs.iter().enumerate() {
            let step = self.same_match(x, y, depth, same)?;
            // `(z _ => a = …)`: the calls before this one are `b`'s, this
            // one is `z`, and those after it are `a`'s.
            let g = &self.ev();
            let (a2, b2) = (a.shift(g, 2, 0)?, b.shift(g, 2, 0)?);
            let mut at = 0;
            let mixed = differing(g, &a2, &b2, 0, &mut |x, y| {
                at += 1;
                Ok(match (at - 1).cmp(&i) {
                    std::cmp::Ordering::Less => y.clone(),
                    std::cmp::Ordering::Equal => Term::Var(1),
                    std::cmp::Ordering::Greater => x.clone(),
                })
            })?;
            let lam = |x: &str, t: Term| {
                Term::Lam(x.into(), Icit::Explicit, Rc::new(t), ProofMark::Unknown)
            };
            let motive = lam("z", lam("e", Term::Eq(None, Rc::new(a2), Rc::new(mixed))));
            proof = Term::transport(motive, proof, step, ProofMark::Unknown);
        }
        Ok(proof)
    }

    /// A proof of `x = y`, calls at `depth` of the helpers of two copies of
    /// one `match`: a hidden theorem over the first's parameters, split as
    /// the first splits them.
    fn same_match(&mut self, x: &Term, y: &Term, depth: usize, same: &mut Same) -> R<Term> {
        let why = || Stop::Skip("two copies of its `match` take different things".into());
        let (Term::Def(h), args) = spine_icit(x) else {
            return Err(why());
        };
        let (h, n) = (*h, args.len());
        let (ty, body, right) = {
            let g = &self.ev();
            let def = g.def(h);
            let (binders, _) = split_pis(def.ty(), Some(n));
            let Some(body) = def
                .computing_body()
                .filter(|_| def.arity() == n && binders.len() == n)
            else {
                return Err(why());
            };
            let left = apps(
                Term::Def(h),
                (args.iter().enumerate()).map(|(i, (_, icit))| (Term::Var(n - 1 - i), *icit)),
            );
            let right = over_params(g, y, &args, depth)?.ok_or_else(why)?;
            let ty = pis(
                &binders,
                Term::Eq(None, Rc::new(left), Rc::new(right.clone())),
            );
            (ty, body.clone(), right)
        };
        let mut names = Vec::new();
        let mut tree = &body;
        while names.len() < n {
            match tree.strip_loc() {
                Term::Lam(x, icit, inner, _) => {
                    names.push((x.clone(), *icit));
                    tree = inner;
                }
                _ => return Err(why()),
            }
        }
        let known = (0..n).map(|l| (Term::Var(0), l + 1)).collect();
        let below = self.same_below(tree, known, n, &right, same)?;
        let proof = lams(&names, below);
        same.made += 1;
        let name: Name = format!("{}.%same{}", same.name, same.made).into();
        let id = kernel::declare_def(
            &mut self.kernel,
            &self.tables,
            &self.unit,
            &name,
            &ty,
            true,
            false,
            same.span,
        )?;
        kernel::define_group(&mut self.kernel, &self.tables, &[(id, proof)])?;
        if let Some(item) = self.unit.module.item {
            self.unit.module.note_def(id, item);
        }
        let given = split_pis(self.kernel.def(id).ty(), Some(n)).0;
        Ok(apps(
            Term::Def(id),
            (args.into_iter().zip(given)).map(|((a, _), b)| (a, b.icit)),
        ))
    }

    /// The proof below `tree`, part of a helper's case tree, that it is
    /// `right` (in the helper's `n` parameters): the tree with a proof at
    /// each end. `known` is what each variable in scope is, with the depth
    /// it is read at: itself, or the constructor a split found it to be.
    fn same_below(
        &mut self,
        tree: &Term,
        known: Vec<(Term, usize)>,
        n: usize,
        right: &Term,
        same: &mut Same,
    ) -> R<Term> {
        self.kernel.machine.budget.nesting("equation compiler")?;
        let depth = known.len();
        match tree.strip_loc() {
            Term::Case(ix, data, branches) => {
                let mut out = Vec::new();
                for (c, b) in branches.iter().enumerate() {
                    let m = b.names.len();
                    let body = match &b.body {
                        Some(body) => {
                            let mut below = known.clone();
                            below[depth - 1 - ix] = (
                                Term::ctor(
                                    *data,
                                    c,
                                    (0..m).map(|f| Term::Var(m - 1 - f)).collect(),
                                ),
                                depth + m,
                            );
                            below.extend((0..m).map(|f| (Term::Var(0), depth + f + 1)));
                            Some(Rc::new(self.same_below(body, below, n, right, same)?))
                        }
                        None => None,
                    };
                    out.push(Branch {
                        names: b.names.clone(),
                        body,
                    });
                }
                Ok(Term::Case(*ix, *data, out.into()))
            }
            Term::NumCase(ix, arms, default) => {
                let mut out = Vec::new();
                for a in arms.iter() {
                    let mut below = known.clone();
                    below[depth - 1 - ix] = (Term::Nat(a.value.clone()), depth);
                    out.push(NumArm {
                        value: a.value.clone(),
                        body: Rc::new(self.same_below(&a.body, below, n, right, same)?),
                    });
                }
                let default = self.same_below(default, known, n, right, same)?;
                Ok(Term::NumCase(*ix, out.into(), Rc::new(default)))
            }
            end => {
                let ends = {
                    let g = &self.ev();
                    let end = settled(g, end, &known, depth)?;
                    // `right` is in the parameters alone.
                    let right = remap(g, right, n, depth, &|l| Some(Term::Var(depth - 1 - l)))?;
                    match right {
                        Some(right) => call_end(g, &settled(g, &right, &known, depth)?, depth)?
                            .map(|other| (end, other)),
                        None => None,
                    }
                };
                match ends {
                    Some((end, other)) => {
                        match self.same_but_matches(&end, &other, depth, same) {
                            // Ends that differ in anything else may still
                            // compute to the same.
                            Err(Stop::Skip(_)) => Ok(Term::Refl),
                            proof => proof,
                        }
                    }
                    None => Ok(Term::Refl),
                }
            }
        }
    }
}

/// `a` with each call of a lifted `match`'s helper where `b` has a call of
/// another replaced by what `pick` gives for the two, in order; skipped
/// where they differ in anything else, or in such calls under a binder.
fn differing(
    g: &Ev,
    a: &Term,
    b: &Term,
    under: usize,
    pick: &mut dyn FnMut(&Term, &Term) -> R<Term>,
) -> R<Term> {
    g.machine.budget.nesting("equation compiler")?;
    let (a, b) = (a.strip_loc(), b.strip_loc());
    if stitchwort_core::value::same_term(a, b) {
        return Ok(a.clone());
    }
    let differ = || {
        Stop::Skip("the copies of its right side differ in more than the `match`es in it".into())
    };
    let lifted = |t: &Term| match t.spine().0.strip_loc() {
        Term::Def(h) if crate::lift::is_match(g.def(*h).path()) => Some(*h),
        _ => None,
    };
    if let (Some(x), Some(y)) = (lifted(a), lifted(b))
        && x != y
    {
        return if under == 0 {
            pick(a, b)
        } else {
            Err(differ())
        };
    }
    let mut theirs = Vec::new();
    rebuild(b, &mut |t, _| {
        theirs.push(t.clone());
        Ok(t.clone())
    })?;
    // The two are one node, whose children are compared in turn.
    let mut failed = None;
    let mut at = 0;
    let mut ours = Vec::new();
    let mixed = rebuild(a, &mut |t, by| {
        let other = theirs.get(at).cloned();
        at += 1;
        let new = match other {
            Some(other) if failed.is_none() => differing(g, t, &other, under + by, pick),
            _ => Err(differ()),
        };
        let new = Rc::new(new.unwrap_or_else(|stop| {
            failed.get_or_insert(stop);
            (**t).clone()
        }));
        ours.push(new.clone());
        Ok(new)
    })?;
    if let Some(stop) = failed {
        return Err(stop);
    }
    let mut children = ours.into_iter();
    let node = rebuild(b, &mut |t, _| {
        Ok(children.next().unwrap_or_else(|| t.clone()))
    })?;
    if at != theirs.len() || !stitchwort_core::value::same_term(&node, &mixed) {
        return Err(differ());
    }
    Ok(mixed)
}

/// `t`, at `depth`, with each of `args` (a helper's arguments there) as the
/// parameter it is given for, the largest first; `None` if anything else of
/// the context is left.
fn over_params(g: &Ev, t: &Term, args: &[(Term, Icit)], depth: usize) -> R<Option<Term>> {
    fn go(
        g: &Ev,
        t: &Term,
        under: usize,
        images: &[(usize, &Term)],
        depth: usize,
    ) -> stitchwort_core::budget::Result<Term> {
        g.machine.budget.nesting("equation compiler")?;
        for (i, image) in images {
            if stitchwort_core::value::same_term(t, &image.shift(g, under, 0)?) {
                // A level past the context, for the parameter.
                return Ok(Term::Var(under + depth + i));
            }
        }
        rebuild(t, &mut |s, by| {
            Ok(Rc::new(go(g, s, under + by, images, depth)?))
        })
    }
    let n = args.len();
    let mut images: Vec<(usize, &Term)> =
        (args.iter().enumerate()).map(|(i, a)| (i, &a.0)).collect();
    images.sort_by_key(|(_, t)| std::cmp::Reverse(t.subterms().count()));
    let marked = go(g, t, 0, &images, depth)?;
    // In `marked`, index `depth + i` is parameter `i`.
    let from = depth + n;
    Ok(remap(g, &marked, from, n, &|l| {
        let i = (from - 1 - l).checked_sub(depth)?;
        Some(Term::Var(n - 1 - i))
    })?)
}

/// `t`, at `depth`, with each variable a split settled as what it is
/// (`known`), as far as splits below settled that further.
fn settled(g: &Ev, t: &Term, known: &[(Term, usize)], depth: usize) -> R<Term> {
    g.machine.budget.nesting("equation compiler")?;
    let mut values: Vec<Option<Term>> = vec![None; depth];
    for l in (0..depth).rev() {
        // A constructor's fields are later variables, settled already.
        let (value, at) = &known[l];
        values[l] = Some(match value {
            Term::Var(_) => Term::Var(depth - 1 - l),
            value => remap(g, &value.shift(g, depth - at, 0)?, depth, depth, &|m| {
                values[m].clone()
            })?
            .ok_or_else(|| Stop::Skip("a split's value couldn't be read".into()))?,
        });
    }
    remap(g, t, depth, depth, &|l| values[l].clone())?
        .ok_or_else(|| Stop::Skip("an end of a `match` couldn't be read".into()))
}

/// The end of the case tree that `call`, a helper's call at `depth`, comes
/// to, in its arguments; `None` where they don't decide it.
fn call_end(g: &Ev, call: &Term, depth: usize) -> R<Option<Term>> {
    let (Term::Def(h), args) = spine_icit(call) else {
        return Ok(None);
    };
    let def = g.def(*h);
    let Some(mut tree) = def.computing_body().filter(|_| def.arity() == args.len()) else {
        return Ok(None);
    };
    for _ in 0..args.len() {
        match tree.strip_loc() {
            Term::Lam(_, _, inner, _) => tree = inner,
            _ => return Ok(None),
        }
    }
    let mut vals: Vec<(Term, usize)> = args.into_iter().map(|(a, _)| (a, depth)).collect();
    loop {
        let next = match tree.strip_loc() {
            Term::Case(ix, data, branches) => {
                let Some((c, fields)) = ctor_view(g, &vals[vals.len() - 1 - ix].0, *data) else {
                    return Ok(None);
                };
                vals.extend(fields.into_iter().map(|f| (f, depth)));
                branches[c].body.as_ref()
            }
            Term::NumCase(ix, arms, default) => {
                let Term::Nat(k) = vals[vals.len() - 1 - ix].0.strip_loc() else {
                    return Ok(None);
                };
                Some(
                    (arms.iter())
                        .find(|a| a.value == *k)
                        .map_or(default, |a| &a.body),
                )
            }
            end => return Ok(Some(instantiate(g, end, vals.len(), &vals, depth)?)),
        };
        match next {
            Some(body) => tree = body,
            None => return Ok(None),
        }
    }
}
