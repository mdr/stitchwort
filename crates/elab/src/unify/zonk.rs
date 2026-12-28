//! Zonking: substituting metavariable solutions back into terms, with the
//! folding and `let` handling that readback needs.

use super::*;

/// Why zonking failed.
#[derive(Debug, PartialEq, Eq)]
pub enum ZonkError {
    /// This metavariable is unsolved.
    Unsolved(usize),
    Resource(ResourceError),
}

impl From<ResourceError> for ZonkError {
    fn from(e: ResourceError) -> ZonkError {
        ZonkError::Resource(e)
    }
}

/// [`zonk_in`], keeping none, outside any `let`.
#[cfg(test)]
pub fn zonk(g: &Unifier<'_>, level: usize, term: &Term) -> std::result::Result<Term, ZonkError> {
    zonk_in(g, level, term, &|_| false, &[])
}

/// Replaces solved metavariables in `term` (with `level` variables in scope,
/// inside the `let`s `lets`) by their solutions. Fails on an unsolved
/// metavariable, except those `keep` allows, which are left in place.
///
/// A metavariable's solution never mentions a `let`'s variable: it was
/// solved where the variable's value is its value (docs/proposals/let.md
/// §6.1 rule 2). So a solution that a program runs, such as a decision
/// procedure found for `if m < 3` after `let m := n + 1`, would compute the
/// value again (`n + 1 < 3`). Where the solution is put back inside the
/// `let`, occurrences of the value's normal form are folded back to the
/// variable, outermost `let` first (so a later one's value, which mentions
/// an earlier one, is recognised). That's the same term to the checker, and
/// the program shares the value; only a form whose type it fixes is folded
/// ([`worth_folding`]), since the variable has only the `let`'s type.
pub(crate) fn zonk_in(
    g: &Unifier<'_>,
    level: usize,
    term: &Term,
    keep: &dyn Fn(usize) -> bool,
    lets: &[Around],
) -> std::result::Result<Term, ZonkError> {
    Ok(zonk_changed(g, level, term, keep, lets, 0, None)?.unwrap_or_else(|| term.clone()))
}

/// How deep [`zonk_changed`] recurses before it finds out, in one loop over
/// the rest of the term ([`Changing`]), which parts it would change, and
/// from then on recurses only into those. Shallow terms, nearly all of them,
/// never pay for the look.
pub(super) const LOOK_AHEAD_DEPTH: usize = 32;

/// The nodes of a term that zonking may change, by address: each that is a
/// metavariable or an application [`empty_row_done`] takes apart, or has
/// one below it. Zonking computes nothing elsewhere, so any other node is
/// its own result. Found by a loop, where zonking recurses on the stack: a
/// deep normal form with its unknowns near the top (2024 day 22's
/// `Nat.iterate 2000 nextSecret x`, about 2,000 deep, read back to see what
/// an application's type still mentions) is zonked without going down it.
pub(super) struct Changing(stitchwort_core::collections::HashSet<*const Term>);

impl Changing {
    fn of(g: &Ev, term: &Term) -> Changing {
        let mut changing = stitchwort_core::collections::HashSet::default();
        // Each node twice: on the way down, then once its children are done.
        let mut pending = vec![(term, false)];
        while let Some((t, children_done)) = pending.pop() {
            if children_done {
                let mut changes = matches!(t, Term::Meta(_)) || empty_row_done(g, t).is_some();
                t.for_each_child(|c, _| changes |= changing.contains(&(c as *const Term)));
                if changes {
                    changing.insert(t as *const Term);
                }
            } else {
                pending.push((t, true));
                t.for_each_child(|c, _| pending.push((c, false)));
            }
        }
        Changing(changing)
    }

    fn changes(&self, term: &Term) -> bool {
        self.0.contains(&(term as *const Term))
    }
}

/// The budget for unfolding a solution to lose an unknown its calls'
/// arguments mention ([`zonk_in`]): the same in every build, `stack`
/// included, as [`cheaply`]'s (SW-962).
pub(super) fn unfolding_limits() -> stitchwort_core::Limits {
    stitchwort_core::Limits {
        work: 100_000,
        stack: 128 * 1024,
        size: 20_000,
        frames: 10_000,
        native_frames: 10_000,
    }
}

/// Whether `term` is a metavariable, or one applied to arguments. Not the
/// erased placeholder's read-back (`ELIDED`), which is no index into the
/// store and has no solution to substitute.
pub(super) fn meta_headed(term: &Term) -> bool {
    let mut head = term.strip_loc();
    while let Term::App(f, _, _) = head {
        head = f.strip_loc();
    }
    matches!(head, Term::Meta(m) if *m != stitchwort_core::value::ELIDED)
}

/// The call a lifted helper's frozen metavariable stands for, or the term a
/// queued check filled its placeholder with (`queue.rs`), if `term` is that
/// metavariable applied to all the variables it is a function of: the call
/// (a term in those variables), and the arguments. A helper's metavariable
/// applied to nothing is read back instead, as it always has been.
pub(super) fn lifted_call<'a>(
    g: &Unifier<'_>,
    term: &'a Term,
) -> Option<(Rc<Term>, bool, Vec<&'a Term>)> {
    let (head, args) = term.spine();
    let Term::Meta(m) = head else { return None };
    let (s, call, annotated) = g.store.lifted_calls.borrow().get(m).cloned()?;
    if args.is_empty() && g.store.meta_frozen(*m) {
        return None;
    }
    (g.meta_solution(*m).is_some() && s == args.len()).then_some((call, annotated, args))
}

/// A lifted helper's call, `?m x y` for the frozen metavariable `?m`, with
/// the call it was solved with put in, its variables replaced by the
/// arguments (zonked). Reading the solution back from its value instead
/// would write out what the call's arguments unfold to: a scrutinee
/// `findThing id xs` as `List.find (t => …) xs` with the calls in its
/// lambda, `Text.decEq` among them, unfolded too (SW-343).
pub(super) fn zonk_call(
    g: &Unifier<'_>,
    level: usize,
    call: &Term,
    annotated: bool,
    args: &[&Term],
    keep: &dyn Fn(usize) -> bool,
    lets: &[Around],
) -> std::result::Result<Term, ZonkError> {
    let _scope = stitchwort_core::open_counts::scope("zonk");
    let n = args.len();
    // A call of no arguments that is a leaf other than an unknown (a waiting
    // literal's number, most often) has nothing in it to zonk or replace.
    if n == 0 && !matches!(call, Term::Meta(_)) {
        let mut leaf = true;
        call.for_each_child(|_, _| leaf = false);
        if leaf {
            return refold(g, call.clone(), level, lets);
        }
    }
    let mut zonked = Vec::with_capacity(n);
    for a in args {
        zonked.push(zonk_in(g, level, a, keep, lets)?);
    }
    // A helper's call is zonked before it is recorded; a queued check's term
    // (`queue.rs`) is recorded when its check returns, and may mention
    // unknowns solved since (a literal's type parameters, say): zonked here,
    // in its own variables.
    let zonked_call;
    let call = if (call.subterms()).any(|(t, _)| matches!(t, Term::Meta(_))) {
        zonked_call = zonk_in(g, n, call, keep, &[])?;
        &zonked_call
    } else {
        call
    };
    if let Some(m) = call.subterms().find_map(|(t, _)| match t {
        Term::Meta(m) if !keep(*m) => Some(*m),
        _ => None,
    }) {
        return Err(ZonkError::Unsolved(m));
    }
    // A queued check's term may annotate a `let`'s lambda it applies
    // (`annotated`, `queue::placeholder_call`); folded back to the `let`'s
    // variable, the annotation says nothing the variable's type doesn't,
    // and is dropped.
    let refold = |term: Term| {
        let term = refold(g, term, level, lets)?;
        if !annotated {
            return Ok(term);
        }
        Ok(unannotate_let_heads(g, &term, level, 0, lets)?.unwrap_or(term))
    };
    // A call of no arguments (a waiting literal's number, say) has no
    // variable to replace.
    if n == 0 {
        return refold(call.clone());
    }
    let failed = std::cell::Cell::new(false);
    let hook = |t: &Term, under: usize| {
        let Term::Var(ix) = t else { return None };
        if *ix < under {
            return None;
        }
        match zonked[n - 1 - (ix - under)].shift(g, under, 0) {
            Ok(t) => Some(t),
            Err(_) => {
                failed.set(true);
                None
            }
        }
    };
    let out = fold_back(g, call, 0, &hook);
    if failed.get() || out.is_err() {
        return Err(ZonkError::Resource(ResourceError::Nesting(
            crate::check::PASS,
        )));
    }
    let out = out.ok().flatten().unwrap_or_else(|| call.clone());
    refold(out)
}

/// `term` (under `under` binders, in `level` variables) with each annotated
/// `let` variable of `lets` applied to an argument, `(x : A) a`, as the
/// variable applied, `x a`: the kernel infers a variable's type, to which
/// `A`, having been checked, is convertible. `None` if there's none.
pub(super) fn unannotate_let_heads(
    g: &Ev,
    term: &Term,
    level: usize,
    under: usize,
    lets: &[Around],
) -> Result<Option<Term>> {
    let failed = std::cell::RefCell::new(None);
    let hook = |t: &Term, under: usize| {
        let Term::App(h, a, i) = t else { return None };
        let Term::Ann(e, _) = h.strip_loc() else {
            return None;
        };
        let Term::Var(ix) = e.strip_loc() else {
            return None;
        };
        let slot = (level + under).checked_sub(ix + 1)?;
        if *ix < under || !lets.iter().any(|(s, _, _)| *s == slot) {
            return None;
        }
        match unannotate_let_heads(g, a, level, under, lets) {
            Ok(new) => Some(Term::App(
                e.clone(),
                new.map_or_else(|| a.clone(), Rc::new),
                *i,
            )),
            Err(err) => {
                failed.replace(Some(err));
                None
            }
        }
    };
    let out = fold_back(g, term, under, &hook)?;
    match failed.into_inner() {
        Some(err) => Err(err),
        None => Ok(out),
    }
}

/// [`zonk_in`]'s pass: `None` if `term` has nothing to replace. What's
/// unchanged is shared, not rebuilt: most of a large elaborated term has no
/// metavariables in it, and rebuilding it (and dropping the old copy) on
/// every pass cost more than the substitution itself.
pub(super) fn zonk_changed(
    g: &Unifier<'_>,
    level: usize,
    term: &Term,
    keep: &dyn Fn(usize) -> bool,
    lets: &[Around],
    depth: usize,
    changing: Option<&Changing>,
) -> std::result::Result<Option<Term>, ZonkError> {
    let found;
    let changing = match changing {
        None if depth >= LOOK_AHEAD_DEPTH => {
            found = Changing::of(g, term);
            Some(&found)
        }
        changing => changing,
    };
    if changing.is_some_and(|c| !c.changes(term)) {
        return Ok(None);
    }
    g.machine.budget.step()?;
    // A child, zonked; `None` if unchanged.
    let go = |t: &Rc<Term>, level| -> std::result::Result<Option<Rc<Term>>, ZonkError> {
        Ok(zonk_changed(g, level, t, keep, lets, depth + 1, changing)?.map(Rc::new))
    };
    let or = |new: Option<Rc<Term>>, old: &Rc<Term>| new.unwrap_or_else(|| old.clone());
    // The arguments, if any changed.
    let all = |ts: &[Rc<Term>]| -> std::result::Result<Option<Vec<Rc<Term>>>, ZonkError> {
        let mut out: Option<Vec<Rc<Term>>> = None;
        for (i, t) in ts.iter().enumerate() {
            if let Some(new) = go(t, level)? {
                out.get_or_insert_with(|| ts[..i].to_vec()).push(new);
            } else if let Some(out) = &mut out {
                out.push(t.clone());
            }
        }
        Ok(out)
    };
    Ok(match term {
        Term::Meta(_) | Term::App(..) if lifted_call(g, term).is_some() => {
            Some(zonk_lifted(g, level, term, keep, lets)?)
        }
        Term::Meta(_) | Term::App(..) if meta_headed(term) => {
            Some(zonk_solved(g, level, term, keep, lets)?)
        }
        Term::Let(..) => zonk_let(g, level, term, keep, lets, depth, changing)?,
        Term::Var(_)
        | Term::Def(_)
        | Term::Nat(_)
        | Term::Chars(_)
        | Term::Sort(_)
        | Term::Refl
        | Term::Meta(_) => None,
        Term::Data(d, args) => all(args)?.map(|args| Term::Data(*d, args)),
        Term::Ctor(d, c, args) => all(args)?.map(|args| Term::Ctor(*d, *c, args)),
        Term::Pi(x, i, a, b, _) => match (go(a, level)?, go(b, level + 1)?) {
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
            go(b, level + 1)?.map(|b| Term::Lam(x.clone(), *i, b, ProofMark::Unknown))
        }
        Term::App(f, a, i) => {
            let app = match (go(f, level)?, go(a, level)?) {
                (None, None) => None,
                (f2, a2) => Some(Term::App(or(f2, f), or(a2, a), *i)),
            };
            match empty_row_done(g, app.as_ref().unwrap_or(term)) {
                Some(value) => Some(value),
                None => app,
            }
        }
        Term::Ann(e, t) => match (go(e, level)?, go(t, level)?) {
            (None, None) => None,
            (e2, t2) => Some(Term::Ann(or(e2, e), or(t2, t))),
        },
        Term::Case(..) | Term::NumCase(..) => {
            zonk_cases(g, level, term, keep, lets, depth, changing)?
        }
        Term::Eq(t, a, b) => {
            let t2 = match t {
                Some(t) => go(t, level)?,
                None => None,
            };
            match (t2, go(a, level)?, go(b, level)?) {
                (None, None, None) => None,
                (t2, a2, b2) => Some(Term::Eq(
                    t.as_ref().map(|t| or(t2, t)),
                    or(a2, a),
                    or(b2, b),
                )),
            }
        }
        Term::J(m, b, p, _) => match (go(m, level)?, go(b, level)?, go(p, level)?) {
            (None, None, None) => None,
            (m2, b2, p2) => Some(Term::J(or(m2, m), or(b2, b), or(p2, p), ProofMark::Unknown)),
        },
        Term::Proj(d, i, t) => go(t, level)?.map(|t| Term::Proj(*d, *i, t)),
        Term::Quot(form, args, e, _) => {
            all(args)?.map(|args| Term::Quot(*form, args, *e, ProofMark::Unknown))
        }
        Term::Loc(span, t) => go(t, level)?.map(|t| Term::Loc(*span, t)),
    })
}

/// [`zonk_changed`] for an application of a lifted helper's unknown: the
/// call it stands for.
#[inline(never)]
pub(super) fn zonk_lifted(
    g: &Unifier<'_>,
    level: usize,
    term: &Term,
    keep: &dyn Fn(usize) -> bool,
    lets: &[Around],
) -> std::result::Result<Term, ZonkError> {
    let (call, annotated, args) = lifted_call(g, term).expect("just found");
    zonk_call(g, level, &call, annotated, &args, keep, lets)
}

/// The metavariable `term` applies to distinct variables, outermost first,
/// as [`crate::check::Ctx::fresh_meta`] writes it, and to how many. Applied
/// so, a solution reads the same but for the variables' names, wherever it
/// stands; a repeated variable can make a stuck cast in it compute (rule K),
/// and so give a term that mentions no variable where the others do.
pub(super) fn as_made(term: &Term) -> Option<(usize, usize)> {
    let (mut head, mut args, mut inner) = (term.strip_loc(), 0, None);
    while let Term::App(f, a, _) = head {
        let Term::Var(ix) = a.strip_loc() else {
            return None;
        };
        if inner.is_some_and(|inner| *ix <= inner) {
            return None;
        }
        inner = Some(*ix);
        args += 1;
        head = f.strip_loc();
    }
    match head {
        Term::Meta(m) => Some((*m, args)),
        _ => None,
    }
}

/// [`zonk_changed`] for a term headed by an unknown: its solution
/// substituted.
///
/// A solution that turns out to mention no variable (a row of abilities, a
/// closed type) is the same term wherever the unknown stands, so it is kept
/// ([`MetaStore::closed_solution`](crate::state::metas::MetaStore)). The
/// unknown is applied to every variable in scope, one more for each line of
/// a block that performs, and so is each unknown in its solution: a call
/// under nested handlers has hundreds of occurrences of a few row unknowns,
/// and applying them all again at each made a block quadratic in its lines
/// (SW-7623).
#[inline(never)]
pub(super) fn zonk_solved(
    g: &Unifier<'_>,
    level: usize,
    term: &Term,
    keep: &dyn Fn(usize) -> bool,
    lets: &[Around],
) -> std::result::Result<Term, ZonkError> {
    let _scope = stitchwort_core::open_counts::scope("zonk");
    // Without gluing a solution is read back unfolded, another term.
    let whole_scope = as_made(term).filter(|_| g.machine.glue.get());
    if let Some((m, args)) = whole_scope
        && let Some(closed) = g.store.closed_solution(m, args)
    {
        return refold(g, closed, level, lets);
    }
    #[cfg(feature = "test-bypass")]
    crate::work_counts::solution_read();
    let env: Vec<Value> = (0..level).map(Value::var_unmarked).collect();
    let mut value = eval(g, &env, term)?;
    if g.machine.glue.get()
        && let Some(flat) = crate::rows::flat_row(g, &value)?
    {
        value = flat;
    }
    let unsolved = |t: &Term| {
        t.subterms().find_map(|(t, _)| match t {
            Term::Meta(m) if !keep(*m) => Some(*m),
            _ => None,
        })
    };
    // Read back as written: the solution substituted, its calls
    // kept as calls, even one that steps at once, so zonking
    // computes nothing a solution doesn't (docs/proposals/
    // folded-calls.md, stage 3; SW-2843).
    let mut solved = quote_as_written(g, level, &value)?;
    if let Some((m, args)) = whole_scope
        && !(solved.subterms()).any(|(t, _)| matches!(t, Term::Meta(_)))
        && crate::matching::free_levels(&solved, level).is_empty()
    {
        g.store.keep_closed_solution(m, args, solved.clone());
    }
    // A call's argument may mention an unknown its unfolding drops
    // (`const 0 []`, the list's element type unknown): then the
    // unfolding, as without gluing, but only within a small budget,
    // since a call that needs more to lose its unknown is better
    // reported unsolved than computed.
    if g.machine.glue.get() && unsolved(&solved).is_some() {
        let unfolded = g
            .machine
            .budget
            .aside(unfolding_limits(), || quote_internal(g, level, &value));
        // Running out of the side budget is "no unfolding"; the
        // operation running out, or being cancelled, is passed on.
        if let Some(e) = g.machine.budget.exhausted() {
            return Err(ZonkError::Resource(e));
        }
        match unfolded {
            Ok(unfolded) => solved = unfolded,
            Err(ResourceError::Work | ResourceError::Size(_) | ResourceError::Depth) => {}
            Err(e) => return Err(ZonkError::Resource(e)),
        }
    }
    if let Some(m) = unsolved(&solved) {
        return Err(ZonkError::Unsolved(m));
    }
    refold(g, solved, level, lets)
}

/// [`zonk_changed`] for a `let`.
#[inline(never)]
pub(super) fn zonk_let(
    g: &Unifier<'_>,
    level: usize,
    term: &Term,
    keep: &dyn Fn(usize) -> bool,
    lets: &[Around],
    depth: usize,
    changing: Option<&Changing>,
) -> std::result::Result<Option<Term>, ZonkError> {
    let _scope = stitchwort_core::open_counts::scope("zonk");
    let Term::Let(x, a, v, b, e, _) = term else {
        unreachable!("a `let`");
    };
    let go = |t: &Rc<Term>, level| -> std::result::Result<Option<Rc<Term>>, ZonkError> {
        Ok(zonk_changed(g, level, t, keep, lets, depth + 1, changing)?.map(Rc::new))
    };
    let or = |new: Option<Rc<Term>>, old: &Rc<Term>| new.unwrap_or_else(|| old.clone());
    let a2 = go(a, level)?;
    let v2 = go(v, level)?;
    let v_now = v2.clone().unwrap_or_else(|| v.clone());
    let env: Vec<Value> = (0..level).map(Value::var_unmarked).collect();
    let a_now = a2.clone().unwrap_or_else(|| a.clone());
    // A derived `==`'s decision for one constructor is read back as written
    // and folded only. Its unfolding is a `match` on the fields' decisions,
    // which `worth_folding` drops (no form but the one as written was kept
    // for any derived type measured), and in a type of hundreds of
    // constructors reading it runs to `cheap_limits`' 10,000 nodes before
    // giving up: 1.8 ms a constructor at 400 (SW-7321).
    let unfolded = &**x != crate::derive::DECISION;
    let normals = cheaply(g, || {
        let ty = eval(g, &env, &a_now)?;
        let proof =
            stitchwort_core::value::mark_of_type(g, &ty, &|_| None, level + 1_000_000)?.is_proof();
        value_forms_reading(g, level, &eval(g, &env, &v_now)?, proof, unfolded)
    });
    let mut normals: Vec<Term> = normals
        .unwrap_or_default()
        .into_iter()
        .filter(|n| worth_folding(g, n))
        .collect();
    // A solution can hold the value as elaborated, annotated: a queued
    // check's term is written with each `let`'s variable as its value
    // (`queue::placeholder_call`). For an annotated lambda (`let check := r
    // => 3 ∈ r.items`, `r`'s type found later) no read-back folds: `type_fixed`
    // doesn't take the bare lambda. The annotation fixes its type as the
    // `let`'s, so it folds as it is. It goes before the read-backs, which
    // are what is under its annotation: folded first, they would leave the
    // variable annotated (`let weights := [600, 600]`, its literals' type
    // found later, as `(weights: List Nat)`), and a later `let`'s value that
    // uses it (`weights.sum`) would no longer be found, and be computed
    // again where its variable was written.
    if matches!(v_now.strip_loc(), Term::Ann(..))
        && !(normals.iter()).any(|n| stitchwort_core::value::same_term(n, &v_now))
    {
        normals.insert(0, v_now.strip_loc().clone());
    }
    // The value as computed where the enclosing `let`s are their values,
    // as they are where the body was elaborated: a solution found there
    // holds this form, which can differ from the value's form with them as
    // variables (`192 * length` steps to a sum when `length` is a call),
    // and is folded first, before its parts are (SW-5953). Only a value
    // that mentions an enclosing `let` can differ, so no other is computed
    // again; and it is read back as written and folded, not unfolded: the
    // unfolding, with the `let`s' values in it, costs as much again as the
    // value's own (35 K steps a constructor of three fields in a derived
    // instance) and mostly runs past `cheap_limits` (SW-5991).
    let mentions_a_let = || {
        let free: std::collections::BTreeSet<usize> = (v_now.subterms())
            .filter_map(|(t, binders)| match t {
                Term::Var(i) | Term::Case(i, ..) | Term::NumCase(i, ..) => i.checked_sub(binders),
                _ => None,
            })
            .collect();
        (lets.iter()).any(|a| a.0 < level && free.contains(&(level - 1 - a.0)))
    };
    let in_context: Vec<Term> = if normals.is_empty() || !mentions_a_let() {
        Vec::new()
    } else {
        cheaply(g, || {
            // Only the `let`s the value reads, directly or through another's
            // value, are evaluated: a block of `n` pattern `let`s, each
            // reading its own tuple, otherwise evaluated every enclosing
            // `let` at each one (SW-6569).
            let slots_read = |term: &Term, scope: usize, out: &mut Vec<usize>| {
                for (t, binders) in term.subterms() {
                    if let Term::Var(i) | Term::Case(i, ..) | Term::NumCase(i, ..) = t
                        && let Some(i) = i.checked_sub(binders)
                        && i < scope
                    {
                        out.push(scope - 1 - i);
                    }
                }
            };
            let mut needed = std::collections::BTreeSet::new();
            let mut pending = Vec::new();
            slots_read(&v_now, level, &mut pending);
            while let Some(slot) = pending.pop() {
                if needed.insert(slot) {
                    for (s, scope, normal) in lets {
                        if *s == slot && *scope <= *s {
                            slots_read(normal, *scope, &mut pending);
                        }
                    }
                }
            }
            let mut values: Vec<Value> = (0..level).map(Value::var_unmarked).collect();
            let mut seen = std::collections::BTreeSet::new();
            for (slot, scope, normal) in lets {
                if *slot < level && *scope <= *slot && needed.contains(slot) && seen.insert(*slot) {
                    #[cfg(feature = "test-bypass")]
                    crate::work_counts::let_value();
                    values[*slot] = eval(g, &values[..*scope], normal)?;
                }
            }
            let ty = eval(g, &env, &a_now)?;
            let proof = stitchwort_core::value::mark_of_type(g, &ty, &|_| None, level + 1_000_000)?
                .is_proof();
            value_forms_reading(g, level, &eval(g, &values, &v_now)?, proof, false)
        })
        .unwrap_or_default()
        .into_iter()
        .filter(|n| {
            worth_folding(g, n)
                && !normals
                    .iter()
                    .any(|m| stitchwort_core::value::same_term(m, n))
        })
        .collect()
    };
    let b2 = if normals.is_empty() {
        go(b, level + 1)?
    } else {
        let mut inner: Vec<Around> = (in_context.into_iter())
            .map(|n| (level, level, Rc::new(n)))
            .collect();
        inner.extend(lets.iter().cloned());
        inner.extend(normals.into_iter().map(|n| (level, level, Rc::new(n))));
        zonk_changed(g, level + 1, b, keep, &inner, depth + 1, changing)?.map(Rc::new)
    };
    Ok(match (a2, v2, b2) {
        (None, None, None) => None,
        (a2, v2, b2) => Some(Term::Let(
            x.clone(),
            or(a2, a),
            or(v2, v),
            or(b2, b),
            *e,
            ProofMark::Unknown,
        )),
    })
}

/// [`zonk_changed`] for a `case` on a constructor or a number.
#[inline(never)]
pub(super) fn zonk_cases(
    g: &Unifier<'_>,
    level: usize,
    term: &Term,
    keep: &dyn Fn(usize) -> bool,
    lets: &[Around],
    depth: usize,
    changing: Option<&Changing>,
) -> std::result::Result<Option<Term>, ZonkError> {
    let go = |t: &Rc<Term>, level| -> std::result::Result<Option<Rc<Term>>, ZonkError> {
        Ok(zonk_changed(g, level, t, keep, lets, depth + 1, changing)?.map(Rc::new))
    };
    let or = |new: Option<Rc<Term>>, old: &Rc<Term>| new.unwrap_or_else(|| old.clone());
    Ok(match term {
        Term::Case(ix, d, branches) => {
            let mut new: Vec<Option<Rc<Term>>> = Vec::with_capacity(branches.len());
            for b in branches.iter() {
                new.push(match &b.body {
                    Some(body) => go(body, level + b.names.len())?,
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
                new.push(go(&a.body, level)?);
            }
            let default2 = go(default, level)?;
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
        _ => unreachable!("a `case`"),
    })
}

/// `v`, for `term` = `doneIn Empty v` or `doneD Total Empty v`: a pure
/// callback of an effect-polymorphic function, checked while its row (and
/// divergence, docs/proposals/partial-stage-3.md §2.2) was still unknown,
/// once the row is the empty one. The same term up to computation (`doneIn
/// Empty v` is `v`), as the plain function's callback is written, so what's
/// shown, hashed and followed by `decreasing` is the plain term.
pub(super) fn empty_row_done(g: &Ev, term: &Term) -> Option<Term> {
    use stitchwort_core::Icit;
    use stitchwort_core::registry::Builtin;
    let Term::App(f, value, Icit::Explicit) = term else {
        return None;
    };
    let Term::App(head, row, Icit::Explicit) = f.strip_loc() else {
        return None;
    };
    let is_ctor = |t: &Term, b: Builtin| {
        matches!(t.strip_loc(), Term::Ctor(data, ctor, fields)
            if fields.is_empty() && g.env.registry().ctor(b) == Some((*data, *ctor)))
    };
    if !is_ctor(row, Builtin::RowEmpty) {
        return None;
    }
    let is_def = |t: &Term, b: Builtin| {
        matches!(t.strip_loc(), Term::App(d, _, Icit::Implicit)
            if matches!(d.strip_loc(), Term::Def(d) if g.env.registry().is_def(b, *d)))
    };
    let done = is_def(head, Builtin::DoneIn)
        || matches!(head.strip_loc(), Term::App(h, div, Icit::Explicit)
            if is_def(h, Builtin::DoneD) && is_ctor(div, Builtin::DivTotal));
    done.then(|| value.as_ref().clone())
}
