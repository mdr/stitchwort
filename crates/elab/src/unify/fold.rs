//! Folding values back into the definitions they came from: `refold`,
//! `fold_back`, and the checks of whether a folded form is worth keeping.

use super::*;

/// `term` (with `level` variables in scope, inside `lets`) with each
/// occurrence of a `let`'s value folded back to its variable: one
/// [`fold_back`] pass per entry of `lets`, in order, each seeing the
/// passes before's result, so a form that only occurs once an earlier one
/// has folded a part of it still folds, and where two forms occur at the
/// same place the earlier wins.
///
/// Most forms occur nowhere in `term`, and a pass of one of those changes
/// nothing, so passes are only run for forms that may occur: one walk
/// ([`first_occurring`]) finds the first form that occurs and its pass is
/// run, and so on from the form after it. That's the same passes on the
/// same terms, less some that would have changed nothing.
pub(crate) fn refold(
    g: &Ev,
    term: Term,
    level: usize,
    lets: &[Around],
) -> std::result::Result<Term, ZonkError> {
    let _scope = stitchwort_core::open_counts::scope("zonk refold");
    // A normal form that mentions variables not in scope can't occur, nor
    // can a `match` ([`Shape::Never`]).
    let forms: Vec<Form> = (lets.iter())
        .filter_map(|(slot, scope, normal)| {
            let by = level.checked_sub(*scope)?;
            let shape = crate::matching::Shape::of(normal);
            (shape != crate::matching::Shape::Never).then_some(Form {
                slot: *slot,
                by,
                normal,
                shape,
            })
        })
        .collect();
    let mut by_shape = ByShape::default();
    for (i, form) in forms.iter().enumerate() {
        by_shape.entry(form.shape).or_default().push(i);
    }
    let mut term = term;
    let mut next = 0;
    // Whether to look for the next form that occurs before making a pass.
    // Not after a pass that folded something: in a chain of `let`s, each
    // form tends to occur once the one before has been folded, and then
    // looking first would be a walk more per form. Looking again after a
    // pass that folded nothing keeps that to one pass wasted per break in
    // the chain.
    let mut look = true;
    while next < forms.len() {
        let at = if look {
            match first_occurring(g, &term, &forms, &by_shape, next) {
                Ok(Some(i)) => i,
                Ok(None) => break,
                // Too deep to walk without folding: the passes as they
                // are, which fail where they would have.
                Err(_) => return passes(g, term, level, &forms[next..]),
            }
        } else {
            next
        };
        #[cfg(feature = "test-bypass")]
        crate::work_counts::refold_pass();
        match pass(g, &term, level, &forms[at])? {
            Some(t) => {
                term = t;
                look = false;
            }
            None => look = true,
        }
        next = at + 1;
    }
    Ok(term)
}

/// An entry of [`refold`]'s `lets` in scope: its slot, how many variables
/// more the term is in than the normal form, the form, and its shape.
struct Form<'a> {
    slot: usize,
    by: usize,
    normal: &'a Rc<Term>,
    shape: crate::matching::Shape,
}

/// Whether `form` is `t`, under `under` binders of the pass, up to proofs:
/// a solution may hold a proof argument read back in another form than
/// the value's, and rule I makes the two the same term to the kernel. The
/// value is moved under the binders without making the moved copy.
fn occurs_at(g: &Ev, form: &Form, t: &Term, under: usize) -> bool {
    #[cfg(feature = "test-bypass")]
    crate::work_counts::refold_compared();
    crate::matching::same_shifted_but_proofs(g, form.normal, t, form.by + under, 0)
}

/// [`refold`]'s pass for one form: [`fold_back`] of `term` with every
/// occurrence of it replaced by its variable.
fn pass(
    g: &Ev,
    term: &Term,
    level: usize,
    form: &Form,
) -> std::result::Result<Option<Term>, ZonkError> {
    let hook = |t: &Term, under: usize| {
        occurs_at(g, form, t, under).then(|| Term::Var(level + under - 1 - form.slot))
    };
    fold_back(g, term, 0, &hook)
        .map_err(|_| ZonkError::Resource(ResourceError::Nesting(crate::check::PASS)))
}

/// One pass per form, in order, without looking first.
fn passes(
    g: &Ev,
    term: Term,
    level: usize,
    forms: &[Form],
) -> std::result::Result<Term, ZonkError> {
    let mut term = term;
    for form in forms {
        if let Some(t) = pass(g, &term, level, form)? {
            term = t;
        }
    }
    Ok(term)
}

/// [`refold`]'s forms by shape: the indices of those of each shape, in
/// order.
type ByShape = HashMap<crate::matching::Shape, Vec<usize>>;

/// The index of the first of `forms` from `from` on that occurs in `term`,
/// if any: one walk over the sub-terms, as [`fold_back`] makes it (it is
/// that walk), comparing only the forms of the sub-term's shape, and only
/// those before the first found so far. Once `from` itself is found there
/// is nothing earlier to look for, and the rest is skipped: the walk's
/// hook "replaces" the sub-terms left, and the term it builds is dropped.
fn first_occurring(
    g: &Ev,
    term: &Term,
    forms: &[Form],
    by_shape: &ByShape,
    from: usize,
) -> Result<Option<usize>> {
    let first = std::cell::Cell::new(usize::MAX);
    let hook = |t: &Term, under: usize| {
        if first.get() == from {
            return Some(Term::Refl);
        }
        if let Some(candidates) = by_shape.get(&crate::matching::Shape::of(t)) {
            let start = candidates.partition_point(|&i| i < from);
            for &i in candidates[start..].iter().take_while(|&&i| i < first.get()) {
                if occurs_at(g, &forms[i], t, under) {
                    first.set(i);
                    break;
                }
            }
        }
        None
    };
    fold_back(g, term, 0, &hook)?;
    Ok((first.get() != usize::MAX).then(|| first.get()))
}

/// [`refold`]'s pass: `term` (under `under` binders of the pass) with each
/// sub-term `hook` replaces replaced, outermost first, or `None` if it
/// replaces none. What's unchanged is shared, not rebuilt: most passes
/// find nothing to fold, and rebuilding (and then dropping) a large normal
/// form once per `let` in scope was most of the cost of lifting.
pub(crate) fn fold_back(
    g: &Ev,
    term: &Term,
    under: usize,
    hook: &dyn Fn(&Term, usize) -> Option<Term>,
) -> Result<Option<Term>> {
    g.machine.budget.nesting(crate::check::PASS)?;
    if let Some(t) = hook(term, under) {
        return Ok(Some(t));
    }
    // A child, folded; `None` if unchanged.
    let go = |t: &Rc<Term>, under| fold_back(g, t, under, hook).map(|t| t.map(Rc::new));
    // The children, if any changed.
    let all = |ts: &[Rc<Term>], under| -> Result<Option<Vec<Rc<Term>>>> {
        let mut out: Option<Vec<Rc<Term>>> = None;
        for (i, t) in ts.iter().enumerate() {
            if let Some(new) = go(t, under)? {
                out.get_or_insert_with(|| ts[..i].to_vec()).push(new);
            } else if let Some(out) = &mut out {
                out.push(t.clone());
            }
        }
        Ok(out)
    };
    let or = |new: Option<Rc<Term>>, old: &Rc<Term>| new.unwrap_or_else(|| old.clone());
    Ok(match term {
        Term::Var(_)
        | Term::Def(_)
        | Term::Nat(_)
        | Term::Chars(_)
        | Term::Sort(_)
        | Term::Refl
        | Term::Meta(_) => None,
        Term::Data(d, args) => all(args, under)?.map(|args| Term::Data(*d, args)),
        Term::Ctor(d, c, args) => all(args, under)?.map(|args| Term::Ctor(*d, *c, args)),
        Term::Pi(x, i, a, b, _) => match (go(a, under)?, go(b, under + 1)?) {
            (None, None) => None,
            (a2, b2) => Some(Term::Pi(
                x.clone(),
                *i,
                or(a2, a),
                or(b2, b),
                ProofMark::Unknown,
            )),
        },
        Term::Lam(x, i, b, _) => {
            go(b, under + 1)?.map(|b| Term::Lam(x.clone(), *i, b, ProofMark::Unknown))
        }
        Term::App(h, a, i) => match (go(h, under)?, go(a, under)?) {
            (None, None) => None,
            (h2, a2) => Some(Term::App(or(h2, h), or(a2, a), *i)),
        },
        Term::Ann(e, t) => match (go(e, under)?, go(t, under)?) {
            (None, None) => None,
            (e2, t2) => Some(Term::Ann(or(e2, e), or(t2, t))),
        },
        Term::Let(x, a, v, b, e, _) => match (go(a, under)?, go(v, under)?, go(b, under + 1)?) {
            (None, None, None) => None,
            (a2, v2, b2) => Some(Term::Let(
                x.clone(),
                or(a2, a),
                or(v2, v),
                or(b2, b),
                *e,
                ProofMark::Unknown,
            )),
        },
        Term::Case(ix, d, branches) => {
            let mut new: Vec<Option<Rc<Term>>> = Vec::with_capacity(branches.len());
            for b in branches.iter() {
                new.push(match &b.body {
                    Some(body) => go(body, under + b.names.len())?,
                    None => None,
                });
            }
            if new.iter().all(Option::is_none) {
                None
            } else {
                Some(Term::Case(
                    *ix,
                    *d,
                    branches
                        .iter()
                        .zip(new)
                        .map(|(b, n)| stitchwort_core::term::Branch {
                            names: b.names.clone(),
                            body: b.body.as_ref().map(|old| or(n, old)),
                        })
                        .collect(),
                ))
            }
        }
        Term::NumCase(ix, arms, default) => {
            let mut new: Vec<Option<Rc<Term>>> = Vec::with_capacity(arms.len());
            for a in arms.iter() {
                new.push(go(&a.body, under)?);
            }
            let default2 = go(default, under)?;
            if new.iter().all(Option::is_none) && default2.is_none() {
                None
            } else {
                Some(Term::NumCase(
                    *ix,
                    arms.iter()
                        .zip(new)
                        .map(|(a, n)| stitchwort_core::term::NumArm {
                            value: a.value.clone(),
                            body: or(n, &a.body),
                        })
                        .collect(),
                    or(default2, default),
                ))
            }
        }
        Term::Eq(t, a, b) => {
            let t2 = match t {
                Some(t) => go(t, under)?,
                None => None,
            };
            match (t2, go(a, under)?, go(b, under)?) {
                (None, None, None) => None,
                (t2, a2, b2) => Some(Term::Eq(
                    t.as_ref().map(|t| or(t2, t)),
                    or(a2, a),
                    or(b2, b),
                )),
            }
        }
        Term::J(m, b, p, _) => match (go(m, under)?, go(b, under)?, go(p, under)?) {
            (None, None, None) => None,
            (m2, b2, p2) => Some(Term::J(or(m2, m), or(b2, b), or(p2, p), ProofMark::Unknown)),
        },
        Term::Proj(d, i, t) => go(t, under)?.map(|t| Term::Proj(*d, *i, t)),
        Term::Quot(form, args, e, _) => {
            all(args, under)?.map(|args| Term::Quot(*form, args, *e, ProofMark::Unknown))
        }
        Term::Loc(span, t) => go(t, under)?.map(|t| Term::Loc(*span, t)),
    })
}

/// `f`'s result, if it's cheap to compute: a `let`'s value's normal form,
/// for [`refold`], which is only an optimisation. A value too large to
/// compute and compare quickly (a long list, say) isn't folded back; that's
/// also where folding would cost more than it saves. Whether it folds shows
/// in the elaborated term, so it is an attempt ([`Budget::attempt`]): its
/// limits are ones that are the same in every build, and its `stack` only
/// applies outside an operation (SW-962).
///
/// [`Budget::attempt`]: stitchwort_core::budget::Budget::attempt
///
/// Steps alone don't make it cheap: a multiplication is one step however
/// large its numbers, so a body that squares a number at each of 40 levels
/// (`fastPow 40 3 e`, a power by squaring with literal fuel) heads for
/// 3^(2^40) well within them (SW-7595). So it also does at most
/// [`CHEAP_WORDS`] words of big-number work.
pub(crate) fn cheaply<T>(g: &Ev, f: impl FnOnce() -> Result<T>) -> Option<T> {
    let _op = g.machine.budget.attempt(cheap_limits());
    (g.machine.budget.limited_words(CHEAP_WORDS, f).ok()).flatten()
}

/// The words of big-number work ([`stitchwort_core::native::number_words`])
/// a computation within [`cheap_limits`] may do: about as long as its
/// steps take, by the ratio of `READ_WORDS` to `READ_STEPS`. A constant,
/// not `STITCHWORT_READ_WORDS`'s count, since whether a value folds shows
/// in the elaborated term.
pub(super) const CHEAP_WORDS: u64 = 128_000_000;

/// [`cheaply`]'s limits: the same in every build, `stack` included (SW-962).
pub(super) fn cheap_limits() -> stitchwort_core::Limits {
    stitchwort_core::Limits {
        work: 100_000,
        stack: 128 * 1024,
        size: 10_000,
        frames: 10_000,
        native_frames: 10_000,
    }
}

/// Whether a `let`'s value, as a normal form, is worth folding back, and
/// safe to: an alias of a variable, or a constant, costs nothing to compute
/// again, and a form whose type it doesn't fix can't be folded back
/// ([`type_fixed`]).
pub(crate) fn worth_folding(g: &Ev, normal: &Term) -> bool {
    !matches!(normal.strip_loc(), Term::Var(_) | Term::Nat(_)) && type_fixed(g, normal)
}

/// Whether every type `term` has, in its context, is the same up to
/// conversion. Folding an occurrence back to a `let`'s variable gives it
/// the variable's type, so a form that also has other types mustn't be
/// folded: with `let e: 2 = 2 := byComputing` in scope, the `Refl` witness
/// of a `Float` literal in a solution would become `e`, a proof of `2 = 2`
/// (SW-3887), and `let xs: List Nat := []` would take `[]: List Bool`. Not
/// fixed: `Refl`, a lambda (its parameter's type isn't written), a
/// constructor of a type with parameters its fields don't fix (`[]`,
/// `None`, `Left 1`), and the forms with no motive written (`match`, `J`).
/// Conservative: a form it can't tell about isn't fixed.
pub(crate) fn type_fixed(g: &Ev, term: &Term) -> bool {
    match term.strip_loc() {
        Term::Var(_)
        | Term::Def(_)
        | Term::Nat(_)
        | Term::Chars(_)
        | Term::Sort(_)
        | Term::Data(..)
        | Term::Eq(..) => true,
        Term::Pi(_, _, a, b, _) => type_fixed(g, a) && type_fixed(g, b),
        Term::Ann(..) => true,
        Term::Let(_, _, _, body, _, _) => type_fixed(g, body),
        Term::Proj(_, _, record) => type_fixed(g, record),
        // A function's result type is its codomain at the arguments, which
        // the term writes, implicit ones included.
        Term::App(..) => match term.spine().0.strip_loc() {
            Term::Var(_) | Term::Def(_) => true,
            Term::Proj(_, _, record) => type_fixed(g, record),
            _ => false,
        },
        Term::Ctor(d, c, fields) => ctor_type_fixed(g, *d, *c, fields),
        Term::Refl
        | Term::Lam(..)
        | Term::Case(..)
        | Term::NumCase(..)
        | Term::J(..)
        | Term::Quot(..)
        | Term::Meta(_) => false,
        Term::Loc(..) => unreachable!("stripped"),
    }
}

/// [`type_fixed`] of constructor `c` of `d` applied to `fields`: its type
/// is `d` at its parameters (the indices follow from them and the fields),
/// and the term doesn't write the parameters, so each must be fixed by a
/// field whose own type is fixed and mentions it where conversion can't
/// lose it (`A` in `head: A` or `tail: List A`). A proof field fixes
/// nothing: [`refold`] compares forms up to proofs, so a form `C p` would
/// also stand for a `C p'` whose `p'` has another type.
pub(super) fn ctor_type_fixed(
    g: &Ev,
    d: stitchwort_core::DataId,
    c: usize,
    fields: &[Rc<Term>],
) -> bool {
    let data = g.data(d);
    let np = data.params().len();
    if np == 0 {
        return true;
    }
    let Some(ctor) = data.ctors().get(c) else {
        return false;
    };
    let mut fixed = vec![false; np];
    for (i, ((_, ty), value)) in ctor.fields.iter().zip(fields).enumerate() {
        let proof = stitchwort_core::value::proof_field(g, d, c, i);
        if !proof && !fixed.iter().all(|f| *f) && type_fixed(g, value) {
            // Field `i`'s type is in the context of the parameters and the
            // `i` fields before it: parameter `k` is `Var(np + i - 1 - k)`.
            for (k, f) in fixed.iter_mut().enumerate() {
                *f = *f || rigidly_mentions(ty, np + i - 1 - k);
            }
        }
    }
    fixed.into_iter().all(|f| f)
}

/// Whether type `ty` mentions variable `ix` where conversion keeps it: as
/// the type itself, or inside a data type's arguments or a function
/// type's parts, which conversion compares part by part.
pub(super) fn rigidly_mentions(ty: &Term, ix: usize) -> bool {
    match ty.strip_loc() {
        Term::Var(i) => *i == ix,
        Term::Data(_, args) => args.iter().any(|a| rigidly_mentions(a, ix)),
        Term::Pi(_, _, a, b, _) => rigidly_mentions(a, ix) || rigidly_mentions(b, ix + 1),
        _ => false,
    }
}

/// A `let` that `term` is inside, in [`zonk_in`]: its level, how many
/// variables its value's normal form is in, and that normal form. That's
/// the context before the `let`, unless a case split has replaced a
/// variable its value uses by a constructor whose fields are bound after
/// the `let`: then it's a context that has those fields too. A `let` may
/// appear more than once, with its value read back in each form
/// ([`value_forms`]), since a solution may hold either.
pub(crate) type Around = (usize, usize, Rc<Term>);

/// `value` read back as written, folded and unfolded, each once: the forms
/// of a `let`'s value that [`refold`] looks for. A solution is written as
/// written ([`zonk_in`]) but falls back to the unfolding where a call can't
/// be written; one solved from a value read back folded holds that form;
/// and a decision's solution is found on the unfolded goal (D484). The
/// as-written form costs no computing, so it comes first; the other two
/// each run within [`cheap_limits`] and [`CHEAP_WORDS`] of their own, and
/// one that doesn't fit is left out, so a value too large to unfold still folds back as written.
///
/// A function has none: every read-back of one is a lambda, which is never
/// [`worth_folding`], and reading back its body can be expensive for
/// nothing (`%sameIff`'s `%k`, whose unfolding ran into the limits after
/// 26 K steps, SW-4905). An annotated lambda folds as elaborated, which the
/// callers look for themselves.
///
/// A `proof` (a value whose type is a proposition) has only its as-written
/// form: its unfolding can be costly, and where a solution holds a proof as
/// an argument at a proof position, [`refold`] skips it, so a later `let`
/// whose value takes the proof (`%b0 := T.%C%0%at %s %e` in derived `Ord`)
/// folds whatever form the solution holds it in. Only a proof held
/// elsewhere, in another form, is left unfolded (SW-4986).
pub(crate) fn value_forms(g: &Ev, level: usize, value: &Value, proof: bool) -> Result<Vec<Term>> {
    value_forms_reading(g, level, value, proof, true)
}

/// [`value_forms`], with the unfolded form left out unless `unfolded`.
pub(super) fn value_forms_reading(
    g: &Ev,
    level: usize,
    value: &Value,
    proof: bool,
    unfolded: bool,
) -> Result<Vec<Term>> {
    let _scope = stitchwort_core::open_counts::scope("value_forms");
    if matches!(value, Value::Lam(..)) {
        return Ok(Vec::new());
    }
    if !g.machine.glue.get() {
        // No calls: the forms are the same.
        return Ok(vec![quote_internal(g, level, value)?]);
    }
    let mut forms = vec![quote_as_written(g, level, value)?];
    if proof {
        return Ok(forms);
    }
    for folded in [true, false] {
        if !folded && !unfolded {
            continue;
        }
        let read = || match folded {
            // Within `cheap_limits`: a form too large to read is left out, so
            // the fallback to the call as written is the `quote_as_written` above.
            #[allow(clippy::disallowed_methods)]
            true => quote_folded(g, level, value),
            false => quote_internal(g, level, value),
        };
        let budget = &g.machine.budget;
        let form = budget.aside(cheap_limits(), || budget.limited_words(CHEAP_WORDS, read));
        // Cancelled, or out of the operation's own stack: passed on.
        if let Some(e) = g.machine.budget.exhausted() {
            return Err(e);
        }
        let Ok(Some(form)) = form else { continue };
        if !(forms.iter()).any(|f| stitchwort_core::value::same_term(f, &form)) {
            forms.push(form);
        }
    }
    Ok(forms)
}
