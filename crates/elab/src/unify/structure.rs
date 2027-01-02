//! The structural rules: comparing the shapes of two values (heads, spines,
//! records, eta), and deciding that two values are apart.

use super::*;

/// Two rows of abilities, each written as one row, if either ends in rows that
/// end in others ([`flat_row`](crate::rows::flat_row)): compared as they are, the
/// tail would be compared three times at each (SW-7643).
#[inline(never)]
fn rows_as_one(g: &Unifier<'_>, a: &Value, b: &Value) -> Result<Option<[Value; 2]>> {
    let as_one = |row: &Value| crate::rows::flat_row(g, row);
    Ok(match (as_one(a)?, as_one(b)?) {
        (None, None) => None,
        (x, y) => Some([
            x.unwrap_or_else(|| a.clone()),
            y.unwrap_or_else(|| b.clone()),
        ]),
    })
}

/// [`unify_step`] after the rules for two calls of one definition: the
/// rules that look at `a` and `b` as they are, then those that force them,
/// then their shapes. Each part is out of line, so that this frame, under
/// every level of a comparison that recurses through it, is small.
#[inline(never)]
pub(super) fn unify_step_rest(
    g: &Unifier<'_>,
    level: usize,
    a: &Value,
    b: &Value,
    work: &mut Vec<Task>,
) -> Result<bool> {
    if let Some(answer) = unforced_rules(g, level, a, b, work)? {
        return Ok(answer);
    }
    match forced_rules(g, level, (a, b), work)? {
        Forced::Answer(answer) => Ok(answer),
        Forced::Shapes(forced_a, forced_b) => {
            // Calls stuck on calls nest as deep as they are written, so they
            // don't stand on [`unify_shapes`]'s frame, the largest here.
            if let (Value::Neutral(h1, s1), Value::Neutral(h2, s2)) = (&forced_a, &forced_b)
                && h1 == h2
                && !matches!(h1, Head::Meta(_))
                && !(cast_at(s1).is_some() && cast_at(s2).is_some())
            {
                if push_field_types(g, level, (&forced_a, &forced_b), work)? {
                    return Ok(true);
                }
                return same_heads(g, level, (&forced_a, &forced_b), (h1, s1, s2), work);
            }
            unify_shapes(g, level, (a, b), (&forced_a, &forced_b), work)
        }
    }
}

/// Whether [`same_field_types`] has the pair to compare for `a` and `b`,
/// which is then in `work`.
#[inline(never)]
fn push_field_types(
    g: &Unifier<'_>,
    level: usize,
    (a, b): (&Value, &Value),
    work: &mut Vec<Task>,
) -> Result<bool> {
    let records = same_field_types(g, level, a, b)?;
    let found = records.is_some();
    work.extend(records);
    Ok(found)
}

/// [`unify_step_rest`]'s rules for `a` and `b` before they're forced: the
/// answer, or `None` to go on.
#[inline(never)]
pub(super) fn unforced_rules(
    g: &Unifier<'_>,
    level: usize,
    a: &Value,
    b: &Value,
    work: &mut Vec<Task>,
) -> Result<Option<bool>> {
    if one_step_apart(g, level, a, b)? {
        return Ok(Some(true));
    }
    if let Some(records) = same_field_calls(g, level, a, b)? {
        work.push(records);
        return Ok(Some(true));
    }
    if meta_against_call(g, level, a, b)? {
        return Ok(Some(true));
    }
    // `0 + x` or `x + 0`: `x` in its place, before the sum is
    // forced, which would compute `x`.
    if let Some(x) = nat_add::zero_summand(&g.ev, a) {
        work.push(Task::Values(level, x, b.clone()));
        return Ok(Some(true));
    }
    if let Some(x) = nat_add::zero_summand(&g.ev, b) {
        work.push(Task::Values(level, a.clone(), x));
        return Ok(Some(true));
    }
    Ok(None)
}

/// What [`forced_rules`] found.
pub(super) enum Forced {
    Answer(bool),
    /// No rule applied: the forced values, to compare by their shapes.
    Shapes(Value, Value),
}

/// [`unify_step_rest`]'s rules for `a` and `b` forced, before their shapes:
/// folded dictionaries, sums and numbers, and rows.
#[inline(never)]
pub(super) fn forced_rules(
    g: &Unifier<'_>,
    level: usize,
    (a, b): (&Value, &Value),
    work: &mut Vec<Task>,
) -> Result<Forced> {
    let a = force(g, a.clone())?;
    let b = force(g, b.clone())?;
    let is_meta = |v: &Value| matches!(v, Value::Neutral(Head::Meta(_), _));
    // A constructor against a stuck field of a call (`(f x).i`, folded) is
    // left to rule 1 below, which keeps the call in what it solves.
    let ctor_against_field = |x: &Value, y: &Value| {
        matches!(x, Value::Ctor(d, 0, _) if is_eta_type(&g.ev, *d))
            && matches!(y, Value::Neutral(Head::Def(_), s) if is_call_field(s))
    };
    // Dictionaries left folded by name (`Def::fold`), as in `conv`: the same
    // one's arguments first (what that solves is kept only if they all
    // unify), otherwise unfolded. A metavariable against one is solved with
    // it, by name, below. Before numbers, as in `conv`.
    if !is_meta(&a)
        && !is_meta(&b)
        && (is_folded(g, &a) || is_folded(g, &b))
        && !ctor_against_field(&a, &b)
        && !ctor_against_field(&b, &a)
    {
        // Products by one number: their other factors, in this comparison.
        if let Some((x, y)) = stitchwort_core::native::same_multiplier(g, &a, &b) {
            work.push(Task::Values(level, x.clone(), y.clone()));
            return Ok(Forced::Answer(true));
        }
        if let (Value::Neutral(Head::Def(i1), s1), Value::Neutral(Head::Def(i2), s2)) = (&a, &b)
            && i1 == i2
            && same_arguments(g, level, s1, s2)?
        {
            return Ok(Forced::Answer(true));
        }
        let a2 = unfold_folded(g, &a)?;
        let b2 = unfold_folded(g, &b)?;
        if a2.is_some() || b2.is_some() {
            work.push(Task::Values(level, a2.unwrap_or(a), b2.unwrap_or(b)));
            return Ok(Forced::Answer(true));
        }
    }
    // A folded call eliminated further by a `J` or an application, as the
    // folded rule above and as in `conv`: the same call's whole spines
    // first (what that solves is kept only if all of it unifies), otherwise
    // unfolded with the rest applied (a `Quot.lift` returning a function,
    // `bumpBy q 3`, against the lift written out).
    if !is_meta(&a) && !is_meta(&b) && (unfolds_head(g, &a) || unfolds_head(g, &b)) {
        if let (Value::Neutral(Head::Def(i1), s1), Value::Neutral(Head::Def(i2), s2)) = (&a, &b)
            && i1 == i2
            && same_arguments(g, level, s1, s2)?
        {
            return Ok(Forced::Answer(true));
        }
        let a2 = unfold_folded_head(g, &a)?;
        let b2 = unfold_folded_head(g, &b)?;
        if a2.is_some() || b2.is_some() {
            work.push(Task::Values(level, a2.unwrap_or(a), b2.unwrap_or(b)));
            return Ok(Forced::Answer(true));
        }
    }
    // A cast that was stuck on an unknown in its ends, which has been
    // solved since so that they meet: its base (rule K). Asked before the
    // two are compared as stuck casts, by their parts.
    if let Some(a2) = fire_cast(g, &a)? {
        work.push(Task::Values(level, a2, b));
        return Ok(Forced::Answer(true));
    }
    if let Some(b2) = fire_cast(g, &b)? {
        work.push(Task::Values(level, a, b2));
        return Ok(Forced::Answer(true));
    }
    // A sum stuck on its first argument, with a folded call in its second,
    // as what R3 and R4 make of it (G2), as in `conv`.
    let reread = |v: &Value| reread_sum(g, v);
    if let Some(a2) = reread(&a)? {
        work.push(Task::Values(level, a2, b));
        return Ok(Forced::Answer(true));
    }
    if let Some(b2) = reread(&b)? {
        work.push(Task::Values(level, a, b2));
        return Ok(Forced::Answer(true));
    }
    // A sum stuck on an unknown, by the rules of `+` read backwards.
    if let Some(answer) = plus_rule(g, level, &a, &b, work)? {
        return Ok(Forced::Answer(answer));
    }
    // Numbers compare by their `k + x` forms (see `conv`): `3` and `Succ ?x`
    // unify by solving `?x` with `2`, and `Succ (x + ?d)` and `Succ (Succ x)`
    // by `plus_rule`.
    if !is_meta(&a) && !is_meta(&b) && (native::nat_like(g, &a) || native::nat_like(g, &b)) {
        return native::compare_lazily(
            g,
            &a,
            &b,
            |x, y| {
                work.push(Task::Values(level, x.clone(), y.clone()));
                Ok(true)
            },
            |x, v| {
                if is_meta(x) {
                    return unify(g, level, x, v);
                }
                // A folded call against a different count of `Succ`s, as
                // in `conv` (SW-2157).
                if let Some(x) = unfold_folded(g, x)? {
                    return nested(g, || run(g, vec![Task::Values(level, x, v.clone())]));
                }
                if let Some(x) = reread(x)? {
                    return nested(g, || run(g, vec![Task::Values(level, x, v.clone())]));
                }
                let mut work = Vec::new();
                match plus_rule(g, level, x, v, &mut work)? {
                    Some(true) => nested(g, || run(g, work)),
                    _ => Ok(false),
                }
            },
        )
        .map(Forced::Answer);
    }
    // A computation type over a row unknown, against a type that settles it
    // (design C's apartness rule).
    if let Some(answer) = row_rule(g, level, &a, &b, work)? {
        return Ok(Forced::Answer(answer));
    }
    Ok(Forced::Shapes(a, b))
}

/// [`unify_step_rest`] by the shapes of `a` and `b`, forced from `unforced_a`
/// and `unforced_b`.
#[inline(never)]
pub(super) fn unify_shapes(
    g: &Unifier<'_>,
    level: usize,
    (unforced_a, unforced_b): (&Value, &Value),
    (a, b): (&Value, &Value),
    work: &mut Vec<Task>,
) -> Result<bool> {
    Ok(match (a, b) {
        (Value::Sort(s), Value::Sort(t)) => s == t,
        (Value::Pi(_, i1, a1, b1, m1), Value::Pi(_, i2, a2, b2, m2)) => {
            if i1 != i2 {
                return Ok(false);
            }
            work.push(Task::Codomains(level, b1.clone(), b2.clone(), m1.or(*m2)));
            work.push(Task::Values(level, (**a1).clone(), (**a2).clone()));
            true
        }
        (Value::Lam(_, _, b1, _), Value::Lam(_, _, b2, _)) if same_closure_solved(g, b1, b2)? => {
            true
        }
        (Value::Lam(..), _) | (_, Value::Lam(..)) => push_bodies(g, level, a, b, work)?,
        // Proof positions as in `conv`: a data type's proof parameters, and
        // a constructor's proof fields.
        (Value::Data(d1, a1), Value::Data(d2, a2)) => {
            if d1 != d2 || a1.len() != a2.len() {
                return Ok(false);
            }
            push_parts(level, a1, a2, &|k| proof_param(g, *d1, k), work);
            true
        }
        (Value::Ctor(d1, c1, a1), Value::Ctor(d2, c2, a2)) => {
            if d1 != d2 || c1 != c2 || a1.len() != a2.len() {
                return Ok(false);
            }
            if let Some([x, y]) = rows_as_one(g, a, b)? {
                work.push(Task::Values(level, x, y));
                return Ok(true);
            }
            push_parts(level, a1, a2, &|k| proof_field(g, *d1, *c1, k), work);
            true
        }
        (Value::Eq(t1, x1, y1), Value::Eq(t2, x2, y2)) => {
            push_equations(work, level, [&**t1, &**x1, &**y1], [&**t2, &**x2, &**y2]);
            true
        }
        (Value::Refl, Value::Refl) => true,
        // Compact lists, as in `conv`: two ranges by their characters.
        (Value::Chars(x), Value::Chars(y)) => x.as_slice() == y.as_slice(),
        // A pending placeholder applied twice (`?p a` against `?p b`, stage
        // 6): its term may ignore an argument, so different arguments don't
        // make the two differ. Its arguments are compared on their own, and
        // if they differ, the whole pair waits for the placeholder.
        (Value::Neutral(Head::Meta(m1), s1), Value::Neutral(Head::Meta(m2), s2))
            if m1 == m2 && pending(g, *m1) =>
        {
            match spine_pairs(level, s1, s2) {
                Some(pairs) => nested(g, || run(g, pairs.into_iter().rev().collect()))?,
                None => false,
            }
        }
        // The same unknown applied twice: its arguments, pairwise.
        (Value::Neutral(Head::Meta(m1), s1), Value::Neutral(Head::Meta(m2), s2)) if m1 == m2 => {
            match spine_pairs(level, s1, s2) {
                Some(pairs) => {
                    work.extend(pairs.into_iter().rev());
                    true
                }
                None => false,
            }
        }
        // Solving a metavariable is a leaf: it builds a solution from the
        // other side, or tries matching last arguments.
        // A frozen metavariable is rigid: against a metavariable that isn't,
        // that one is solved; against anything else, they differ.
        (Value::Neutral(Head::Meta(m1), s1), Value::Neutral(Head::Meta(m2), s2))
            if frozen(g, *m1) != frozen(g, *m2) =>
        {
            let (m, spine, other) = if frozen(g, *m1) {
                (*m2, s2, a)
            } else {
                (*m1, s1, b)
            };
            solve(g, level, m, spine, other)? || first_order(g, level, m, spine, other)?
        }
        // A number literal waiting for its type (K4) against the same
        // numeral at a known type (D2110, step 4.3): `k` checked at `Nat` is
        // the numeral `k`, and at `Int` is `OfNat k`, whether it waited or
        // not, so its term is forced to be `other`. The placeholder is
        // solved with it, though frozen (only here: its check's fill then
        // finds it solved and compares, invariant 2), and the type it waits
        // on is compared with that type. A placeholder applied to more than
        // variables isn't a pattern: the pair fails, as for any frozen one.
        (Value::Neutral(Head::Meta(m), spine), other)
        | (other, Value::Neutral(Head::Meta(m), spine))
            if let Some((waits_on, ty)) = literal_seen_through(g, *m, other) =>
        {
            if solve(g, level, *m, spine, other)? {
                work.push(Task::Values(level, waits_on, ty));
                true
            } else {
                false
            }
        }
        (Value::Neutral(Head::Meta(m), _), _) | (_, Value::Neutral(Head::Meta(m), _))
            if frozen(g, *m) =>
        {
            let awaited =
                |v: &Value| matches!(v, Value::Neutral(Head::Meta(m), _) if awaited_helper(g, *m));
            awaited(a) || awaited(b)
        }
        (Value::Neutral(Head::Meta(_), _), Value::Neutral(..))
        | (Value::Neutral(..), Value::Neutral(Head::Meta(_), _))
            if same_field_records(g, level, a, b)? =>
        {
            true
        }
        (Value::Neutral(..), Value::Neutral(..))
            if let Some(records) = same_field_types(g, level, a, b)? =>
        {
            work.push(records);
            true
        }
        // Two unknowns, one of which may ignore arguments that aren't
        // variables (`Meta::ignorable`): the other is solved with it if it
        // can be, so that the one that may ignore stays unsolved, rather
        // than being solved with a pruned copy of the other that may not
        // (SW-3890).
        (Value::Neutral(Head::Meta(m1), s1), Value::Neutral(Head::Meta(m2), s2))
            if g.store.meta_ignorable(*m1).is_some() != g.store.meta_ignorable(*m2).is_some() =>
        {
            let (m, spine, other, (n, n_spine, n_other)) = if g.store.meta_ignorable(*m1).is_some()
            {
                (*m2, s2, a, (*m1, s1, b))
            } else {
                (*m1, s1, b, (*m2, s2, a))
            };
            solve(g, level, m, spine, other)?
                || solve(g, level, n, n_spine, n_other)?
                || first_order(g, level, n, n_spine, n_other)?
        }
        (Value::Neutral(Head::Meta(m), spine), other)
        | (other, Value::Neutral(Head::Meta(m), spine)) => {
            solve(g, level, *m, spine, other)?
                || by_instance(g, level, *m, spine, other, work)?
                || first_order(g, level, *m, spine, other)?
        }
        // A range against anything else but a metavariable (which is solved
        // with the range itself, above): its first cell, as a constructor.
        // So `Cons ?c ?tail ~ "ab"` solves `?c` with `MkChar 97 byComputing` and
        // `?tail` with the range `"b"`.
        (Value::Chars(_), _) => {
            work.push(Task::Values(level, expand_step(g, a.clone()), b.clone()));
            true
        }
        (_, Value::Chars(_)) => {
            work.push(Task::Values(level, a.clone(), expand_step(g, b.clone())));
            true
        }
        // Two stuck casts: by their ends' type, ends, motive and base, then
        // what is applied to them; never by their proofs, as in `conv`
        // (docs/proposals/full-proof-irrelevance-audit.md, finding B).
        (Value::Neutral(_, s1), Value::Neutral(_, s2))
            if cast_at(s1).is_some() && cast_at(s2).is_some() =>
        {
            push_casts(level, s1, s2, work)
        }
        // (Two neutral values with the same head never get here:
        // [`unify_step_rest`] compares them.)
        //
        // Two different definitions stuck on a `case`: by their case trees,
        // as in `conv` (`same_stuck_trees`). What that solves is kept only
        // if they're equal. Pairs of calls found equal are remembered for the
        // rest of the outermost such comparison, and forgotten if a solution
        // is taken back (a new `meta_epoch`), so a chain of helpers each
        // calling the next in several branches is compared once per level.
        (Value::Neutral(Head::Def(i1), s1), Value::Neutral(Head::Def(i2), s2))
            if i1 != i2 && opens_by_tree(g, a) && opens_by_tree(g, b) =>
        {
            different_stuck_trees(g, level, (a, b), (s1, s2))?
        }
        // Record eta, rule 1, as in `conv` (docs/proposals/record-eta.md
        // §6.3, §8): a constructor of a type with eta against an unknown
        // value, field by field against its projections; so `{ row = ?r, ..
        // }` against `p` solves `?r` as `p.row`. Unknowns come first (their
        // arms are above). Not against a value stuck on an unsolved unknown,
        // which may still compute to a constructor (it waits, as before),
        // and not inside `first_order`, whose pairs needn't have one type
        // (the same-type contract rule 1 relies on).
        (Value::Ctor(d, 0, fs), n @ Value::Neutral(..))
        | (n @ Value::Neutral(..), Value::Ctor(d, 0, fs))
            if is_eta_type(&g.ev, *d) && !NO_ETA.with(|c| c.get()) && !blocked(g, n)? =>
        {
            // The fields of a call that computed to `n` are taken of the
            // call ([`project_call`]): the same values, by definition, with
            // the call kept in what they solve, as rule 2 keeps it.
            let unforced = if std::ptr::eq(n, a) {
                unforced_a
            } else {
                unforced_b
            };
            push_fields(g, level, (*d, fs), (n, unforced), work);
            true
        }
        _ => push_eta(&g.ev, level, a, b, work)?,
    })
}

/// [`unify_shapes`] where `a` or `b` is a lambda: their bodies, or its body and
/// the other value applied, as a pair to unify.
#[inline(never)]
fn push_bodies(
    g: &Unifier<'_>,
    level: usize,
    a: &Value,
    b: &Value,
    work: &mut Vec<Task>,
) -> Result<bool> {
    let (x, y) = match (a, b) {
        (Value::Lam(_, _, b1, m1), Value::Lam(_, _, b2, m2)) => {
            let fresh = Value::var_marked(level, m1.or(*m2));
            (b1.apply(g, fresh.clone())?, b2.apply(g, fresh)?)
        }
        (Value::Lam(_, i, b, mark), other) | (other, Value::Lam(_, i, b, mark)) => {
            let Some(other) = applicable(&g.ev, other)? else {
                return Ok(false);
            };
            let fresh = Value::var_marked(level, *mark);
            (b.apply(g, fresh.clone())?, apply_icit(g, other, fresh, *i)?)
        }
        _ => unreachable!("one of them is a lambda"),
    };
    work.push(Task::Values(level + 1, x, y));
    Ok(true)
}

/// The parameters of two types, or the fields of two constructors, as pairs to
/// unify, the first first: a proof, by `is_proof` of its place, as one.
#[inline(never)]
fn push_parts(
    level: usize,
    xs: &[Value],
    ys: &[Value],
    is_proof: &dyn Fn(usize) -> bool,
    work: &mut Vec<Task>,
) {
    for (k, (x, y)) in xs.iter().zip(ys).enumerate().rev() {
        work.push(if is_proof(k) {
            Task::Proof(level, x.clone(), y.clone())
        } else {
            Task::Values(level, x.clone(), y.clone())
        });
    }
}

/// The parts of the spines `s1` and `s2` of two stuck casts, as pairs to unify;
/// `false` if more is applied to one than to the other.
#[inline(never)]
fn push_casts(level: usize, s1: &Spine, s2: &Spine, work: &mut Vec<Task>) -> bool {
    let (i, j) = (cast_at(s1).unwrap(), cast_at(s2).unwrap());
    let (
        Elim::J {
            motive: m1,
            base: b1,
            ends: Some(e1),
            ..
        },
        Elim::J {
            motive: m2,
            base: b2,
            ends: Some(e2),
            ..
        },
    ) = (&s1[i], &s2[j])
    else {
        unreachable!("found by cast_at")
    };
    match (s1.len() - i == s2.len() - j)
        .then(|| spine_pairs(level, &s1[i + 1..], &s2[j + 1..]))
        .flatten()
    {
        Some(rest) => {
            work.extend(rest.into_iter().rev());
            let pairs = [
                (&**b1, &**b2),
                (&**m1, &**m2),
                (&e1.y, &e2.y),
                (&e1.x, &e2.x),
                (&e1.ty, &e2.ty),
            ];
            for (x, y) in pairs {
                work.push(Task::Values(level, x.clone(), y.clone()));
            }
            true
        }
        None => false,
    }
}

/// The parts of two equations, `t1`, `x1`, `y1` of `x1 = y1` at `t1` and
/// those of the other, as pairs to unify, the first first.
#[inline(never)]
pub(super) fn push_equations(work: &mut Vec<Task>, level: usize, xs: [&Value; 3], ys: [&Value; 3]) {
    // Pushed last-first, so they're unified first-first.
    for (x, y) in xs.iter().zip(ys).rev() {
        work.push(Task::Values(level, (*x).clone(), y.clone()));
    }
}

/// Record eta ([`unify_shapes`]): the fields `fs` of a constructor of `d`
/// against the projections of `n`, the neutral value forced from
/// `unforced`, as pairs to unify, the first first.
#[inline(never)]
pub(super) fn push_fields(
    g: &Unifier<'_>,
    level: usize,
    (d, fs): (stitchwort_core::DataId, &[Value]),
    (n, unforced): (&Value, &Value),
    work: &mut Vec<Task>,
) {
    for (k, x) in fs.iter().enumerate().rev() {
        let projected = match unforced {
            call @ Value::Call(..) => project_call(d, k, call.clone()),
            _ => project(d, k, n.clone()),
        };
        work.push(if proof_field(g, d, 0, k) {
            Task::Proof(level, x.clone(), projected)
        } else {
            Task::Values(level, x.clone(), projected)
        });
    }
}

/// [`unify_shapes`] for two neutral values `a` and `b` with the same head
/// `h1`, applied to the spines `s1` and `s2`.
#[inline(never)]
pub(super) fn same_heads(
    g: &Unifier<'_>,
    level: usize,
    (a, b): (&Value, &Value),
    (h1, s1, s2): (&Head, &Spine, &Spine),
    work: &mut Vec<Task>,
) -> Result<bool> {
    let def = match h1 {
        Head::Def(f) => Some(*f),
        _ => None,
    };
    Ok(
        if let Some(f) = def
            && sealed(g, f)
        {
            // A hidden opaque call, a proof (rule F), or a call of a member
            // of the group being checked: compared by its arguments, as
            // the kernel compares them.
            match spine_pairs(level, s1, s2) {
                Some(_) if alike_stuck(g, a, b) => true,
                Some(pairs) => nested(g, || run(g, pairs.into_iter().rev().collect()))?,
                None => false,
            }
        } else if underapplied(g, a).is_none() && underapplied(g, b).is_none() {
            // Eta for definitions doesn't apply, so the spines must match.
            // Calls stuck on an unknown may be equal without that, once it
            // is solved: their spines are compared here, so that if they
            // differ, the calls are put aside whole ([`run`]). A call
            // whose spine mentions an unknown, frozen or not and however
            // deep, may unfold once it's solved; only one stuck on an
            // unknown `blocked` sees is put aside, or, in a comparison that
            // may wait ([`unify_waiting`]), on a placeholder the queue still
            // has to fill: `Ord.compare.cost a b ≤ 11` against a cost that
            // computes to `c + 2 ≤ 11`, which `≤` has taken to `c ≤ 9`, so
            // the spines differ though the calls agree once it is filled
            // (SW-5851).
            match spine_pairs(level, s1, s2) {
                Some(pairs)
                    if matches!(h1, Head::Def(_))
                        && (blocked(g, a)?
                            || blocked(g, b)?
                            || stuck_on_pending(g, level, a)?
                            || stuck_on_pending(g, level, b)?
                            || waits_for_unknown(g, a)?
                            || waits_for_unknown(g, b)?) =>
                {
                    if alike_stuck(g, a, b) {
                        return Ok(true);
                    }
                    let trail = g.store.meta_trail.borrow().len();
                    let same = nested(g, || run(g, pairs.into_iter().rev().collect()))?;
                    note_lossy(g, trail);
                    same
                }
                Some(pairs)
                    if matches!(h1, Head::Def(_))
                        && (may_mention_meta(s1) || may_mention_meta(s2)) =>
                {
                    work.extend(pairs.into_iter().rev());
                    true
                }
                // Two calls of one definition stuck on a `case`, with no
                // unknown in sight: equal arguments make them equal, but
                // different ones don't make them different, so then
                // they're compared by their case trees, as `conv` does
                // (G6, docs/core.md). Whatever the failed try solved is
                // taken back first. A "different" is remembered only if
                // neither spine may mention an unknown (`same_stuck_trees`).
                Some(pairs) if opens_by_tree(g, a) && opens_by_tree(g, b) => {
                    if alike_stuck(g, a, b) {
                        return Ok(true);
                    }
                    let trail = g.store.meta_trail.borrow().len();
                    let arguments = |_: CompareAt<'_>| -> Result<bool> {
                        let spines = nested(g, || run(g, pairs.into_iter().rev().collect()))?;
                        if !spines {
                            undo_since(g, trail);
                        }
                        Ok(spines)
                    };
                    let same = same_stuck_trees(
                        g,
                        level,
                        a,
                        b,
                        Relation::Unify,
                        !NO_ETA.with(|c| c.get()) && !may_mention_meta(s1) && !may_mention_meta(s2),
                        arguments,
                        &mut |l, x, y| unify_in(g, l, x, y),
                    )?;
                    if !same {
                        undo_since(g, trail);
                    }
                    same
                }
                Some(pairs) => {
                    work.extend(pairs.into_iter().rev());
                    true
                }
                None => false,
            }
        } else {
            // A function: the spines, or else eta. The one place this
            // recurses, once per level of nested partially applied
            // definitions.
            let spines = match spine_pairs(level, s1, s2) {
                Some(_) if alike_stuck(g, a, b) => true,
                Some(pairs) => {
                    let mut same = true;
                    for pair in pairs {
                        if !unify_pair(g, pair)? {
                            same = false;
                            break;
                        }
                    }
                    same
                }
                None => false,
            };
            spines || push_eta(&g.ev, level, a, b, work)?
        },
    )
}

/// [`unify_shapes`] for two different definitions, `a` and `b` applied to
/// `s1` and `s2`, stuck on a `case`: by their case trees, as in `conv`.
#[inline(never)]
pub(super) fn different_stuck_trees(
    g: &Unifier<'_>,
    level: usize,
    (a, b): (&Value, &Value),
    (s1, s2): (&Spine, &Spine),
) -> Result<bool> {
    let trail = g.store.meta_trail.borrow().len();
    let settled = !NO_ETA.with(|c| c.get()) && !may_mention_meta(s1) && !may_mention_meta(s2);
    let same = same_stuck_trees(
        g,
        level,
        a,
        b,
        Relation::Unify,
        settled,
        |_| Ok(false),
        &mut |l, x, y| unify_in(g, l, x, y),
    )?;
    if !same {
        undo_since(g, trail);
    }
    Ok(same)
}

thread_local! {
    /// Set while `first_order` pairs last arguments, whose types needn't
    /// agree: record eta is off there.
    static NO_ETA: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Record eta (docs/proposals/record-eta.md §8): the same field of an
/// unknown and of another value, `?b.items` against `b.items`, compared by
/// their records first. Rule 2 leaves a call stuck on `?b` at `?b.items`
/// while the same call on `b` runs on to `b.items`; without eta, both stopped
/// at a call of the projection function (`Bag.items ?b` against `Bag.items
/// b`), whose arguments were unified. This keeps that answer. One field
/// doesn't determine `?b`, so it's a first try only: undone if the records
/// don't unify, and what it solves is noted as lossy.
pub(super) fn same_field_records(
    g: &Unifier<'_>,
    level: usize,
    a: &Value,
    b: &Value,
) -> Result<bool> {
    let (Value::Neutral(h1, s1), Value::Neutral(h2, s2)) = (a, b) else {
        return Ok(false);
    };
    let (Some(Elim::Proj(d1, i1)), Some(Elim::Proj(d2, i2))) = (s1.last(), s2.last()) else {
        return Ok(false);
    };
    if (d1, i1) != (d2, i2) {
        return Ok(false);
    }
    // A stuck field of a call kept by name, `(f x).i` (`Frame::CallField`,
    // `is_folded`), is a `Def` head whose spine is the call's arguments and
    // then projections. Its record is the call `f x`, glued, which forces to
    // what `f x` computed to; as the neutral `f x` it would claim the call
    // is stuck itself, and so never equal to `?r.f` (`(Cavern.grid c).rows`
    // against `?c.grid.rows`). Any other `Def` head is a definition that is
    // stuck, and stays one without the projection.
    let record = |v: &Value, h: &Head, s: &Spine| {
        let spine = Spine::from(s[..s.len() - 1].to_vec());
        match h {
            Head::Def(id) if g.machine.glue.get() && is_folded(g, v) => {
                Value::Call(*id, spine, Default::default())
            }
            _ => Value::Neutral(*h, spine),
        }
    };
    let trail = g.store.meta_trail.borrow().len();
    let task = Task::Values(level, record(a, h1, s1), record(b, h2, s2));
    if nested(g, || run(g, vec![task]))? {
        note_lossy(g, trail);
        Ok(true)
    } else {
        undo_since(g, trail);
        Ok(false)
    }
}

/// Lazy delta, aimed narrowly (docs/proposals/proofs-about-definitions.md
/// §5 A, D2341): a call of one definition with an unknown for a whole
/// argument, `Effect.bind (?p ()) ?j`, against a call of another, `line ()`,
/// is equal to it if unfolding the other a step at a time, to its body with
/// its own calls still folded, reaches a call of the first definition whose
/// arguments unify with these. What that solves is kept, unlike for two
/// calls of one definition compared in [`unify_step`]'s first rule: the
/// unknown blocks the first call's computation while the other's goes on,
/// so comparing their unfoldings can't solve it.
///
/// Only the side with no such unknown is unfolded, at most
/// [`UNFOLD_STEPS`] times. `false`, with nothing solved, if the heads don't
/// meet or the arguments don't unify, and the caller compares the two as
/// before. A call whose unknowns are deeper, `List.sum [?x, ..?xs]`, can
/// take a step itself, so the unfoldings are compared as before: solving
/// from arguments there can choose another solution than they would.
pub(super) fn one_step_apart(g: &Unifier<'_>, level: usize, a: &Value, b: &Value) -> Result<bool> {
    match meeting(g, a, b, false)? {
        Some((_, spine, args)) => same_arguments(g, level, &spine, &args),
        None => Ok(false),
    }
}

/// Where [`one_step_apart`] finds `a` and `b` meet: the definition, the
/// spine of the call with an unknown argument, and that of the other call
/// unfolded to one of the same definition. `abbreviation`: also where the
/// two compute to the same outer layer, if the other call is the
/// definition with arguments filled in, one unfolding away
/// ([`unify_abbreviation`]).
pub(super) fn meeting(
    g: &Unifier<'_>,
    a: &Value,
    b: &Value,
    abbreviation: bool,
) -> Result<Option<(DefId, Spine, Spine)>> {
    let (Value::Call(i1, s1, _), Value::Call(i2, s2, _)) = (a, b) else {
        return Ok(None);
    };
    // Fields of calls aren't calls of their definition.
    if i1 == i2 || !g.machine.glue.get() || is_call_field(s1) || is_call_field(s2) {
        return Ok(None);
    }
    let (head, spine, other) = match (unknown_argument(g, s1)?, unknown_argument(g, s2)?) {
        (true, false) => (*i1, s1, b.clone()),
        (false, true) => (*i2, s2, a.clone()),
        _ => return Ok(None),
    };
    let steps = if !same_outer_layer(&force(g, a.clone())?, &force(g, b.clone())?) {
        UNFOLD_STEPS
    } else if abbreviation {
        1
    } else {
        return Ok(None);
    };
    Ok(unfold_to(g, head, other, steps)?.map(|args| (head, spine.clone(), args)))
}

/// The arguments of a call of `head` that call `other` reaches by
/// unfolding a step at a time, at most `steps` times, its own calls still
/// folded; `None` if it doesn't reach one.
pub(super) fn unfold_to(
    g: &Unifier<'_>,
    head: DefId,
    mut other: Value,
    steps: usize,
) -> Result<Option<Spine>> {
    for _ in 0..steps {
        let Value::Call(id, args, _) = &other else {
            return Ok(None);
        };
        other = unfold_once(g, *id, args.clone())?;
        if let Value::Call(id, args, _) = &other
            && *id == head
            && !is_call_field(args)
        {
            return Ok(Some(args.clone()));
        }
    }
    Ok(None)
}

/// `a` against `b`, where one is a call with an unknown argument and the
/// other a call of another definition that is the first's with arguments
/// filled in (`ReadsIn ?inv ?p ?spec` against `Reads starting Written`,
/// `Reads` defined as `ReadsIn any`): `None` if they aren't, or else
/// whether their arguments unify, solving the unknowns. [`unify`] leaves
/// such pairs to their unfoldings when both compute to the same outer
/// layer, as these compute to `∀`s, and there `?inv.holds m` meets
/// `Unit`, which no first-order solution makes equal (SW-3534). Only the
/// elaborator's comparison with an expected type as written asks this,
/// after the plain comparison failed: inside [`unify`], solving from the
/// arguments where the unfoldings would also meet can choose another
/// solution (examples/accept/lazy-delta-deeper-unknown.sw).
pub(crate) fn unify_abbreviation(
    g: &Unifier<'_>,
    level: usize,
    a: &Value,
    b: &Value,
) -> Result<Option<bool>> {
    match meeting(g, a, b, true)? {
        Some((_, spine, args)) => Ok(Some(same_arguments(g, level, &spine, &args)?)),
        None => Ok(None),
    }
}

/// How many one-step unfoldings [`one_step_apart`] takes before giving up.
pub(super) const UNFOLD_STEPS: usize = 4;

/// Whether two forced values have the same outermost layer, or one is an
/// unknown: then comparing them as they are takes a step (by their spines,
/// fields or bodies, or by solving the unknown), and [`one_step_apart`]
/// leaves them to that. `List.sum ?xs` and `aimedDepth b rest` both
/// compute to a `List.foldLeft` stuck on its list, whose spines solve
/// `?xs`; `Effect.bind (?p ()) ?j` is stuck on `?p ()` where `line ()`
/// computes further.
pub(super) fn same_outer_layer(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::Neutral(Head::Meta(_), _), _) | (_, Value::Neutral(Head::Meta(_), _)) => true,
        (Value::Neutral(h1, _), Value::Neutral(h2, _)) => h1 == h2,
        (Value::Ctor(d1, c1, _), Value::Ctor(d2, c2, _)) => d1 == d2 && c1 == c2,
        (Value::Data(d1, _), Value::Data(d2, _)) => d1 == d2,
        _ => std::mem::discriminant(a) == std::mem::discriminant(b),
    }
}

/// Whether `spine` has an argument, and each is an unsolved unknown (applied to
/// the context, perhaps) that isn't frozen.
pub(super) fn all_unknown_arguments(g: &Unifier<'_>, spine: &[Elim]) -> Result<bool> {
    let mut any = false;
    for elim in spine {
        if let Elim::App(arg, _) = elim {
            match force_solved(g, arg.clone())? {
                Value::Neutral(Head::Meta(m), _) if !frozen(g, m) => any = true,
                _ => return Ok(false),
            }
        }
    }
    Ok(any)
}

/// Whether some argument in `spine` is, once solutions are put in, an
/// unknown that can still be solved, or one applied: `?p ()`, `?j`.
pub(super) fn unknown_argument(g: &Unifier<'_>, spine: &[Elim]) -> Result<bool> {
    for elim in spine {
        if let Elim::App(arg, _) = elim
            && let Value::Neutral(Head::Meta(m), _) = force_solved(g, arg.clone())?
            && !frozen(g, m)
        {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Whether the spines of two calls of one definition unify, element by
/// element: the calls are glued or folded, and are compared by their
/// unfoldings if this fails, as the kernel does. Proof arguments are equal
/// by rule I, and unfolding never reads a proof (rules K, S and F), so this
/// agrees with unfolding. What that solves is kept only if they all do.
pub(super) fn same_arguments(
    g: &Unifier<'_>,
    level: usize,
    s1: &[Elim],
    s2: &[Elim],
) -> Result<bool> {
    let Some(pairs) = spine_pairs(level, s1, s2) else {
        return Ok(false);
    };
    let trail = g.store.meta_trail.borrow().len();
    for pair in pairs {
        let same = match pair {
            Task::Values(..) => nested(g, || run_undone(g, pair))?,
            pair => unify_pair(g, pair)?,
        };
        if !same {
            undo_since(g, trail);
            return Ok(false);
        }
    }
    Ok(true)
}

/// [`same_arguments`], but only if that solves no metavariable: two calls
/// whose arguments unify only by solving one are compared by their
/// unfoldings instead, with nothing solved, as without gluing. Solving
/// from the arguments can choose a different solution than the unfoldings
/// would (`Nat.div m d ?ok` against `Nat.div m d p` solves `?ok := p`,
/// where `Nat.div`'s unfolding doesn't mention the proof and leaves `?ok`
/// to `auto`), which would change elaborated terms; gluing doesn't change
/// them until folded read-back (docs/proposals/folded-calls.md §7, stage 2).
/// What the arguments would have solved is kept for a [`Task::Fill`].
pub(super) fn same_arguments_solving_nothing(
    g: &Unifier<'_>,
    level: usize,
    s1: &[Elim],
    s2: &[Elim],
) -> Result<Arguments> {
    let trail = g.store.meta_trail.borrow().len();
    let open = g.attempt.argument_checks.get();
    let same = {
        let _open = ScopedCell::set(&g.attempt.argument_checks, open + 1);
        same_arguments(g, level, s1, s2)?
    };
    if !same {
        return Ok(Arguments::Different);
    }
    // Inside another such comparison (`open > 0`), whose caller takes back
    // whatever it solves, the solutions stay, so that they are among those
    // the outer one found its arguments to need (`items ?k p` in the
    // arguments of `Parse.runFrom`, whose unfolding forces it).
    if g.store.meta_trail.borrow().len() > trail && !g.attempt.solving_arguments.get() && open == 0
    {
        let solved = solved_since(g, trail);
        undo_since(g, trail);
        return Ok(Arguments::Solving(solved));
    }
    Ok(Arguments::Same)
}

/// What [`same_arguments_solving_nothing`] found.
pub(super) enum Arguments {
    /// They unify, solving nothing.
    Same,
    /// They unify only by solving these unknowns, which was taken back.
    Solving(Rc<[usize]>),
    Different,
}

/// Whether record eta is off here ([`NO_ETA`]).
pub(super) fn without_eta() -> bool {
    NO_ETA.with(|c| c.get())
}

/// Undoes the metavariable solutions made since the trail was `len` long.
pub(crate) fn undo_since(g: &Unifier<'_>, len: usize) {
    let mut metas = g.store.metas.borrow_mut();
    let mut trail = g.store.meta_trail.borrow_mut();
    if trail.len() > len {
        g.store.undone_to_trail();
        g.attempt.forget_lossy_since(len);
    }
    while trail.len() > len {
        let (m, old) = trail.pop().expect("longer");
        if let Some(meta) = metas.get_mut(m) {
            meta.solution = old;
        }
    }
}

/// The pairs of values in two spines, or `None` if they differ in length or
/// their eliminations don't match. Proof arguments are paired like any
/// others, and rule I answers for them ([`unify_step`]).
pub(super) fn spine_pairs(level: usize, s1: &[Elim], s2: &[Elim]) -> Option<Vec<Task>> {
    if s1.len() != s2.len() {
        return None;
    }
    let mut pairs = Vec::new();
    for pair in s1.iter().zip(s2) {
        match pair {
            (Elim::App(x, _), Elim::App(y, _)) => {
                pairs.push(Task::Values(level, x.clone(), y.clone()));
            }
            (
                Elim::J {
                    motive: m1,
                    base: b1,
                    ..
                },
                Elim::J {
                    motive: m2,
                    base: b2,
                    ..
                },
            ) => {
                pairs.push(Task::Values(level, (**m1).clone(), (**m2).clone()));
                pairs.push(Task::Values(level, (**b1).clone(), (**b2).clone()));
            }
            (Elim::Proj(d1, i1), Elim::Proj(d2, i2)) if d1 == d2 && i1 == i2 => {}
            _ => return None,
        }
    }
    Some(pairs)
}

/// One pair from [`spine_pairs`], unified on its own.
pub(super) fn unify_pair(g: &Unifier<'_>, pair: Task) -> Result<bool> {
    match pair {
        Task::Values(l, x, y) => unify_in(g, l, &x, &y),
        Task::Proof(l, x, y) => proof_position(g, l, &x, &y),
        Task::Codomains(..) | Task::Later(..) | Task::Open(..) | Task::Fill(..) => {
            unreachable!("not from spine_pairs")
        }
    }
}

/// Two values at a position the kernel's comparison skips: a proof
/// (docs/proposals/proof-irrelevance.md §7.5). If the whole of one side is
/// an unknown that can be solved, it's solved with the other side, as
/// anywhere else: that keeps implicit proof arguments and `auto`'s
/// placeholders working, and the two have one type (§7.4), so the solution
/// is well typed. Otherwise the position is opaque: equal, without looking
/// inside either side or solving anything from what's there.
pub(super) fn proof_position(g: &Unifier<'_>, level: usize, a: &Value, b: &Value) -> Result<bool> {
    let a = force(g, a.clone())?;
    let b = force(g, b.clone())?;
    for (side, other) in [(&a, &b), (&b, &a)] {
        if let Value::Neutral(Head::Meta(m), spine) = side
            && !frozen(g, *m)
        {
            let trail = g.store.meta_trail.borrow().len();
            if solve(g, level, *m, spine, other)? {
                return Ok(true);
            }
            undo_since(g, trail);
        }
    }
    Ok(true)
}

/// `v` as it can be applied to an argument, or `None` if it can't. A
/// comparison of values of different types (the last arguments
/// [`first_order`] pairs up, say) can put a function against a constructor,
/// which is simply unequal. A glued call is applied as its unfolding, so
/// that is computed first (as in the kernel's eta): its callers have forced
/// both sides, but nothing here depends on that.
pub(super) fn applicable(g: &Ev, v: &Value) -> Result<Option<Value>> {
    let v = force(g, v.clone())?;
    Ok(matches!(v, Value::Lam(..) | Value::Neutral(..)).then_some(v))
}

/// Eta for definitions: pushes both sides applied to a fresh variable, or
/// returns `false` if neither is a partially applied definition.
pub(super) fn push_eta(
    g: &Ev,
    level: usize,
    a: &Value,
    b: &Value,
    work: &mut Vec<Task>,
) -> Result<bool> {
    let next = |v| stitchwort_core::value::next_parameter(g, v);
    let Some((icit, mark)) = next(a).or_else(|| next(b)) else {
        return Ok(false);
    };
    let (Some(a), Some(b)) = (applicable(g, a)?, applicable(g, b)?) else {
        return Ok(false);
    };
    let fresh = Value::var_marked(level, mark);
    work.push(Task::Values(
        level + 1,
        apply_icit(g, a, fresh.clone(), icit)?,
        apply_icit(g, b, fresh, icit)?,
    ));
    Ok(true)
}

/// `?f … t = D args`, not a pattern, where `?f` is a type constructor that
/// waiting obligations ask an interface of (`Functor ?f`): `?f` is the
/// lambda the interface's one instance for `D` has, `x => D … x …`, with the
/// argument it leaves open taken from `t` and the others from `args`
/// (docs/proposals/lawful-monad.md §4.5 item 3). So `Option (Option Nat)`
/// against `?f (?f ?a)` makes `?f` `x => Option x`, and `Result Nat Text`
/// against `?f ?a` makes it `x => Result x Text`, over the value as
/// `Result`'s instance is, where taking the last argument would pick the
/// error.
///
/// There is one instance per interface and type name, so nothing is
/// guessed. Nothing is solved, and the pair goes on to the other rules,
/// without such an obligation, when `D` has no instance of one of the
/// interfaces asked, or when two of them leave different arguments open
/// (`check::Ctx::mismatch` says which, `former_note`).
pub(super) fn by_instance(
    g: &Unifier<'_>,
    level: usize,
    m: usize,
    spine: &[Elim],
    other: &Value,
    work: &mut Vec<Task>,
) -> Result<bool> {
    let Some(instances) = g.instances else {
        return Ok(false);
    };
    let (Value::Data(d, args), Some((Elim::App(t, Icit::Explicit), scope))) =
        (other, spine.split_last())
    else {
        return Ok(false);
    };
    if g.attempt.obligations.borrow().is_empty() {
        return Ok(false);
    }
    let asked = crate::interfaces::former_obligations(g, &g.attempt.obligations.borrow(), m)?;
    let Some(open) = agreed_open_argument(g, instances, &asked, *d, scope.len())? else {
        return Ok(false);
    };
    let Some(given) = args.get(open) else {
        return Ok(false);
    };
    let mut opened_args: Vec<Value> = args.iter().cloned().collect();
    opened_args[open] = Value::var_unmarked(level);
    let mut opened = scope.to_vec();
    opened.push(Elim::App(Value::var_unmarked(level), Icit::Explicit));
    let trail = g.store.meta_trail.borrow().len();
    if solve(
        g,
        level + 1,
        m,
        &opened,
        &Value::Data(*d, opened_args.into()),
    )? {
        work.push(Task::Values(level, t.clone(), given.clone()));
        return Ok(true);
    }
    undo_since(g, trail);
    Ok(false)
}

/// The unknowns that `a` and `b` each apply to something, and `a` to something
/// that `b` doesn't: `?r` in `Nat → ?r n` and `(x: Nat) → ?r x`. Two such
/// applications may be equal though their arguments differ, once `?r` is
/// known, as it may ignore them. None where either is large.
pub(crate) fn applied_on_both_sides(
    g: &Unifier<'_>,
    level: usize,
    a: &Value,
    b: &Value,
) -> Result<HashSet<usize>> {
    let (Some(a), Some(b)) = (
        quote_at_most(g, level, a, KNOWN_CAP)?,
        quote_at_most(g, level, b, KNOWN_CAP)?,
    ) else {
        return Ok(HashSet::default());
    };
    let applied = |t: &Term| -> Vec<(usize, Vec<Term>, usize)> {
        (t.subterms())
            .filter_map(|(t, under)| {
                let (Term::Meta(m), args) = t.spine() else {
                    return None;
                };
                let args: Vec<Term> = args.into_iter().cloned().collect();
                (!args.is_empty() && !frozen(g, *m)).then_some((*m, args, under))
            })
            .collect()
    };
    let there = applied(&b);
    Ok((applied(&a).into_iter())
        .filter(|(m, args, under)| {
            let mut others = there.iter().filter(|(n, ..)| n == m).peekable();
            let same = |at: &[Term]| {
                at.len() == args.len()
                    && (at.iter().zip(args)).all(|(x, y)| crate::matching::same(x, y))
            };
            others.peek().is_some() && others.all(|(_, at, below)| below != under || !same(at))
        })
        .map(|(m, ..)| m)
        .collect())
}

/// Whether `a` and `b` are one unknown, applied.
pub(crate) fn same_unknown(g: &Ev, a: &Value, b: &Value) -> Result<bool> {
    Ok(matches!(
        (force(g, a.clone())?, force(g, b.clone())?),
        (Value::Neutral(Head::Meta(m), _), Value::Neutral(Head::Meta(n), _)) if m == n
    ))
}

/// `a` against `b`, one of them `?f t` and the other `D arg`, where `D` takes
/// that one argument and no other: `?f` is `x => D x`, and `t` is `arg`, whatever
/// is waiting to be solved. `Option (Option Nat)` against `?f (?f ?a)`, for
/// `join: f (f a) → f a` (SW-5313). A type of two arguments, `Result Nat Text`,
/// could be read as `?f ?a` over either, so it isn't; nor is `D` where its
/// parameter isn't of the type `?f` takes (`Fin 3`, for `?f: Type → Type`). `?f`
/// could also ignore what it is given, so a caller asks this last. Nor where an
/// interface is asked of `?f`, whose instances say what it may be
/// ([`by_instance`]).
pub(crate) fn unify_container(g: &Unifier<'_>, level: usize, a: &Value, b: &Value) -> Result<bool> {
    let (a, b) = (force(g, a.clone())?, force(g, b.clone())?);
    let ((Value::Neutral(Head::Meta(m), spine), Value::Data(d, args))
    | (Value::Data(d, args), Value::Neutral(Head::Meta(m), spine))) = (&a, &b)
    else {
        return Ok(false);
    };
    let (Some((Elim::App(t, Icit::Explicit), scope)), [arg]) = (spine.split_last(), &args[..])
    else {
        return Ok(false);
    };
    let [(_, param)] = g.env.data(*d).params() else {
        return Ok(false);
    };
    // What an interface is asked of is worked out by its instances alone.
    let asked = crate::interfaces::former_obligations(g, &g.attempt.obligations.borrow(), *m)?;
    if frozen(g, *m) || !asked.is_empty() {
        return Ok(false);
    }
    let param = eval(g, &[], param)?;
    let left = Value::Neutral(Head::Meta(*m), scope.to_vec().into());
    let Some(Known::Type(taken)) = arg_type(g, t, &left, Icit::Explicit)? else {
        return Ok(false);
    };
    if !unify(g, level, &taken, &param)? {
        return Ok(false);
    }
    let fresh = Value::var_unmarked(level);
    let opened: Vec<Elim> = (scope.iter().cloned())
        .chain([Elim::App(fresh.clone(), Icit::Explicit)])
        .collect();
    let applied = Value::Data(*d, vec![fresh].into());
    Ok(solve(g, level + 1, *m, &opened, &applied)? && unify(g, level, t, arg)?)
}

/// For [`by_instance`]: the argument of `d` that every interface in `asked`
/// leaves open, where each has an instance for `d` and all agree, and `?f`
/// is applied to the `scope` variables it was made with and one argument
/// more. `None` otherwise.
pub(crate) fn agreed_open_argument(
    g: &Ev,
    instances: &crate::state::Instances,
    asked: &[(stitchwort_core::DataId, usize)],
    d: stitchwort_core::DataId,
    scope: usize,
) -> Result<Option<usize>> {
    let mut agreed = None;
    for (interface, made_with) in asked {
        if *made_with != scope {
            return Ok(None);
        }
        let Some(open) = crate::interfaces::open_argument(g, instances, *interface, d)? else {
            return Ok(None);
        };
        if agreed.is_some_and(|a| a != open) {
            return Ok(None);
        }
        agreed = Some(open);
    }
    Ok(agreed)
}

/// When `?m … x = f … y` isn't a pattern (`x` isn't a variable), tries
/// matching the last arguments and then the rest: `?m … = f …` and `x = y`.
/// This finds *a* solution, not necessarily the most general one, which is
/// fine because the kernel re-checks the result.
///
/// Unlike every other rule here, this one pairs values that needn't have the
/// same type: `?p True = t ?g` (with `?p: Bool → Type` and `t: (Nat → Nat)
/// → Type`) would solve `?g: Nat → Nat` with `True`, and the elaborator
/// evaluates `?g 0` long before the kernel sees it (SW-919). So the pairs
/// are refused when their types are known to differ ([`apart`]).
pub(super) fn first_order(
    g: &Unifier<'_>,
    level: usize,
    m: usize,
    spine: &[Elim],
    other: &Value,
) -> Result<bool> {
    let Value::Neutral(head, other_spine) = other else {
        return Ok(false);
    };
    let (Some((Elim::App(x, i1), rest1)), Some((Elim::App(y, i2), rest2))) =
        (spine.split_last(), other_spine.split_last())
    else {
        return Ok(false);
    };
    if i1 != i2 {
        return Ok(false);
    }
    let left = Value::Neutral(Head::Meta(m), rest1.to_vec().into());
    let right = Value::Neutral(*head, rest2.to_vec().into());
    // The heads' types first: `?le ?x ?z = all ys p` makes `?le ?x`'s
    // type, `?a → Bool` (with `?le: ?a → ?a → Bool`), the same as `all
    // ys`'s, `(b → Bool) → Bool`, so `?a` is `b → Bool`, and pairing `?x`
    // with `ys`, a `List b`, is refused below. Without it `?a` is unknown
    // when each pair is looked at, and both are taken, solving `?le` with a
    // function of another type (SW-4564).
    learn_types(g, level, &left, &right)?;
    let types_agree = learn_types(g, level, x, y)?;
    let arg_types = (arg_type(g, x, &left, *i1)?, arg_type(g, y, &right, *i2)?);
    if known_apart(g, level, arg_types)? || apart(g, level, &left, &right)? {
        return Ok(false);
    }
    // `x` and `y` needn't have one type here, so two proofs are equal by
    // rule I only once their types are known to agree; otherwise only if
    // they're the same proof. Else `?m h1 = f h2`, with `h1` and `h2`
    // proving different statements, would solve `?m := f` with the wrong
    // type (docs/proposals/full-proof-irrelevance-audit.md, finding D).
    if !types_agree && both_proofs(g, x, y)? && !stitchwort_core::value::same_value(x, y) {
        return Ok(false);
    }
    let mark = g.store.meta_trail.borrow().len();
    let same = {
        // Put back however `unify_in` ends, a panic too: a parallel check
        // goes on checking on a thread whose worker caught one.
        struct Restore(bool);
        impl Drop for Restore {
            fn drop(&mut self) {
                NO_ETA.with(|c| c.set(self.0));
            }
        }
        let _restore = Restore(NO_ETA.with(|c| c.replace(true)));
        unify_in(g, level, x, y)
    };
    if !same? {
        return Ok(false);
    }
    // Pairing the last arguments can solve `?m` itself: `?m a b = f c ?m`
    // pairs `b` with `?m`. If that made it something that can't be applied
    // (a constructor, say), the two sides differ, and the solution is taken
    // back: comparing anything with `?m a` would apply it, and core panics
    // on that (SW-924, found by search).
    if !rest1.is_empty()
        && let Some(solved) = g.meta_solution(m)
        && applicable(&g.ev, &solved)?.is_none()
    {
        undo_since(g, mark);
        return Ok(false);
    }
    unify(g, level, &left, &right)
}

/// For [`first_order`], about to pair `a` with `b`: if both their types are
/// known in full ([`type_of`]), they are unified, so that the unknowns in
/// them (an unknown's recorded type `?a`) are solved before [`apart`]
/// looks at the next pair. Equal values have equal types, so a solution
/// found here is one the pairing needs anyway. If the types don't unify,
/// whatever that solved is taken back and nothing is learned: [`apart`]
/// still decides whether to refuse, as it did before. `true` when the two
/// types were known and unified.
pub(super) fn learn_types(g: &Unifier<'_>, level: usize, a: &Value, b: &Value) -> Result<bool> {
    let (Some(Known::Type(ta)), Some(Known::Type(tb))) = (type_of(g, a)?, type_of(g, b)?) else {
        return Ok(false);
    };
    let mark = g.store.meta_trail.borrow().len();
    if !unify(g, level, &ta, &tb)? {
        undo_since(g, mark);
        return Ok(false);
    }
    Ok(true)
}

/// What a value's type is known to be, for [`apart`]: the type itself, or
/// only its outermost form.
pub(super) enum Known {
    Type(Value),
    Form(Rigid),
}

/// Whether values `a` and `b` (in a context of `level` variables) surely
/// have different types: both types are known, as far as their outermost
/// forms (and a function type's domain and codomain), and those differ. Only
/// a guard: `false` whenever either type is unknown.
pub(super) fn apart(g: &Unifier<'_>, level: usize, a: &Value, b: &Value) -> Result<bool> {
    known_apart(g, level, (type_of(g, a)?, type_of(g, b)?))
}

/// [`apart`], on what's known of the two types.
pub(super) fn known_apart(
    g: &Unifier<'_>,
    level: usize,
    types: (Option<Known>, Option<Known>),
) -> Result<bool> {
    let (Some(ta), Some(tb)) = types else {
        return Ok(false);
    };
    match (ta, tb) {
        (Known::Type(ta), Known::Type(tb)) => types_apart(g, level, &ta, &tb, 2),
        (Known::Type(t), Known::Form(f)) | (Known::Form(f), Known::Type(t)) => {
            Ok(form(g, &t)?.is_some_and(|tf| tf != f))
        }
        (Known::Form(fa), Known::Form(fb)) => Ok(fa != fb),
    }
}

/// What's known of the type of `x`, the argument `f` is applied to: its own
/// ([`type_of`]) if that's in full, else the domain of `f`'s type, when
/// that's known. A variable has no type of its own here, but in `?p [b]`,
/// with `?p: List Bool → Type`, `[b]` is a `List Bool` (SW-5485).
pub(super) fn arg_type(g: &Unifier<'_>, x: &Value, f: &Value, icit: Icit) -> Result<Option<Known>> {
    let own = type_of(g, x)?;
    if matches!(own, Some(Known::Type(_))) {
        return Ok(own);
    }
    if let Some(Known::Type(ty)) = type_of(g, f)?
        && let Value::Pi(_, i, dom, ..) = force(g, ty)?
        && i == icit
    {
        return Ok(Some(Known::Type((*dom).clone())));
    }
    Ok(own)
}

/// Whether types `a` and `b` surely differ: their forms do, or, for `depth`
/// levels, two function types' domains or codomains do, or two applications
/// of one data type have arguments that do. An argument that isn't a type (a
/// number, a constructor) has no form, so it never counts.
pub(super) fn types_apart(
    g: &Unifier<'_>,
    level: usize,
    a: &Value,
    b: &Value,
    depth: usize,
) -> Result<bool> {
    let a = force(g, a.clone())?;
    let b = force(g, b.clone())?;
    if let (Value::Pi(_, i1, d1, c1, _), Value::Pi(_, i2, d2, c2, _)) = (&a, &b) {
        if i1 != i2 {
            return Ok(true);
        }
        if depth == 0 {
            return Ok(false);
        }
        let fresh = Value::var_unmarked(level);
        return Ok(types_apart(g, level, d1, d2, depth - 1)?
            || types_apart(
                g,
                level + 1,
                &c1.apply(g, fresh.clone())?,
                &c2.apply(g, fresh)?,
                depth - 1,
            )?);
    }
    // Two applications of one data type differ when an argument does:
    // `List Char` and `List Told` (SW-5473), which `first_order` would
    // otherwise pair, solving a `Char` unknown with a `Told`.
    if let (Value::Data(d1, args1), Value::Data(d2, args2)) = (&a, &b)
        && d1 == d2
    {
        if depth == 0 {
            return Ok(false);
        }
        for (x, y) in args1.iter().zip(args2.iter()) {
            if types_apart(g, level, x, y, depth - 1)? {
                return Ok(true);
            }
        }
        return Ok(false);
    }
    Ok(match (form(g, &a)?, form(g, &b)?) {
        (Some(fa), Some(fb)) => fa != fb,
        _ => false,
    })
}

/// The outermost form of type `ty`, if no solution of an unknown can change
/// it ([`rigid_head`]). A type variable doesn't count: an unknown's
/// recorded type is in the context it was made in, where its arguments may
/// since stand for other values.
pub(super) fn form(g: &Ev, ty: &Value) -> Result<Option<Rigid>> {
    let ty = force(g, ty.clone())?;
    Ok(rigid_head(g, &ty).filter(|r| *r != Rigid::Var))
}

/// What's known of `v`'s type without a context: a constructor's
/// ([`ctor_type`], else its form), a number's, a text's, a type's, a
/// function's form; a definition's, or an unknown's recorded one
/// ([`stitchwort_core::globals::Meta::ty`]), applied to its arguments.
/// `None` for a variable, or anything else.
pub(super) fn type_of(g: &Unifier<'_>, v: &Value) -> Result<Option<Known>> {
    type_within(g, v, CTOR_TYPE_DEPTH)
}

/// How deep [`ctor_type`] looks into fields for a constructor's
/// parameters: `[[True]]` is a `List (List Bool)`, two levels.
pub(super) const CTOR_TYPE_DEPTH: usize = 3;

/// [`type_of`], looking at most `depth` constructors deep.
///
/// Depth: `depth` counts down, from [`CTOR_TYPE_DEPTH`].
pub(super) fn type_within(g: &Unifier<'_>, v: &Value, depth: usize) -> Result<Option<Known>> {
    let v = force(g, v.clone())?;
    let (ty, args) = match &v {
        Value::Ctor(d, c, fields) => {
            return Ok(Some(match ctor_type(g, *d, *c, fields, depth)? {
                Some(ty) => Known::Type(ty),
                None => Known::Form(Rigid::Data(*d)),
            }));
        }
        Value::Chars(_) => {
            return Ok(g.env.builtins().text.as_ref().map(|text| {
                let char = Value::Data(text.char, Vec::new().into());
                Known::Type(Value::Data(text.list, vec![char].into()))
            }));
        }
        Value::Nat(_) | Value::NatAdd(..) => {
            return Ok(g.env.builtins().nat.map(|d| Known::Form(Rigid::Data(d))));
        }
        Value::Sort(_) | Value::Pi(..) | Value::Data(..) | Value::Eq(..) => {
            return Ok(Some(Known::Form(Rigid::Sort)));
        }
        Value::Refl => return Ok(Some(Known::Form(Rigid::Eq))),
        Value::Lam(..) => return Ok(Some(Known::Form(Rigid::Pi))),
        Value::Neutral(Head::Def(id), spine) | Value::Call(id, spine, _) => {
            (g.def(*id).ty_value().clone(), &spine[..])
        }
        Value::Neutral(Head::Meta(m), spine) => match g.store.meta_type(*m) {
            Some((ty, arity)) if arity <= spine.len() => (ty, &spine[arity..]),
            _ => return Ok(None),
        },
        _ => return Ok(None),
    };
    // The value so far, for a projection's later fields, whose types mention
    // the earlier ones.
    let (head, start) = match &v {
        Value::Neutral(h, spine) => (Some(*h), spine.len() - args.len()),
        _ => (None, 0),
    };
    let mut ty = ty;
    for (k, elim) in args.iter().enumerate() {
        match elim {
            Elim::App(arg, _) => {
                let Value::Pi(_, _, _, cod, _) = force(g, ty)? else {
                    return Ok(None);
                };
                ty = cod.apply(g, arg.clone())?;
            }
            Elim::Proj(d, i) => {
                let (Value::Data(d2, params), Some(head)) = (force(g, ty)?, head) else {
                    return Ok(None);
                };
                let data = g.data(*d);
                if d2 != *d || data.ctors().len() != 1 {
                    return Ok(None);
                }
                let Value::Neutral(_, spine) = &v else {
                    return Ok(None);
                };
                let record = Value::Neutral(head, Spine::from(spine[..start + k].to_vec()));
                let mut env: Vec<Value> = params.to_vec();
                for j in 0..*i {
                    env.push(project(*d, j, record.clone()));
                }
                let Some((_, field)) = data.ctors()[0].fields.get(*i) else {
                    return Ok(None);
                };
                ty = eval(g, &env, field)?;
            }
            _ => return Ok(None),
        }
    }
    Ok(Some(Known::Type(ty)))
}

/// The type of constructor `c` of `d` with `fields`, in full, when its
/// fields show every parameter: each parameter is the type of a field
/// declared with exactly that parameter as its type, so `[True]`, whose
/// head is declared `A`, is a `List Bool` (SW-5485). `None` for a type with
/// indices, or when a parameter has no such field (`Nil`) or that field's
/// type isn't known in full (a variable).
pub(super) fn ctor_type(
    g: &Unifier<'_>,
    d: stitchwort_core::DataId,
    c: usize,
    fields: &[Value],
    depth: usize,
) -> Result<Option<Value>> {
    let data = g.data(d);
    let n = data.params().len();
    if depth == 0 || !data.indices().is_empty() {
        return Ok(None);
    }
    let Some(ctor) = data.ctors().get(c) else {
        return Ok(None);
    };
    let mut params: Vec<Option<Value>> = vec![None; n];
    // Field `j`'s type is in the context of the parameters then fields
    // `0..j`, so its `Var(k)` is parameter `n - 1 - (k - j)` when `k ≥ j`.
    for (j, ((_, ty), field)) in ctor.fields.iter().zip(fields).enumerate() {
        if let Term::Var(k) = ty.strip_loc()
            && *k >= j
            && *k - j < n
            && params[n - 1 - (*k - j)].is_none()
            && let Some(Known::Type(t)) = type_within(g, field, depth - 1)?
        {
            params[n - 1 - (*k - j)] = Some(t);
        }
    }
    Ok(params
        .into_iter()
        .collect::<Option<Vec<_>>>()
        .map(|params| Value::Data(d, params.into())))
}

/// The same field of two records of a type with parameters, whose records
/// don't unify yet, `(?d.decide ?x ?y).holds` against `(List.decEq f xs
/// ys).holds`: their types' parameters unified, and the records left to the
/// main comparison, which can put them aside until the unknown in the way
/// is solved. A projection doesn't keep its record type's parameters
/// (`Term::Proj`), where a call of the projection function did (`Decidable.holds
/// [p] d`), so without this the parameters' unknowns (`?x`, `?y`) would be
/// lost. Lossy, as [`same_field_records`] is: the pair it gives is a
/// sufficient condition, not a necessary one.
pub(super) fn same_field_types(
    g: &Unifier<'_>,
    level: usize,
    a: &Value,
    b: &Value,
) -> Result<Option<Task>> {
    let (Value::Neutral(h1, s1), Value::Neutral(h2, s2)) = (a, b) else {
        return Ok(None);
    };
    let (Some(Elim::Proj(d1, i1)), Some(Elim::Proj(d2, i2))) = (s1.last(), s2.last()) else {
        return Ok(None);
    };
    if (d1, i1) != (d2, i2) || g.data(*d1).params().is_empty() {
        return Ok(None);
    }
    // As in [`same_field_records`]: a stuck field of a call kept by name has
    // the call, glued, as its record.
    let record = |v: &Value, h: &Head, s: &Spine| {
        let spine = Spine::from(s[..s.len() - 1].to_vec());
        match h {
            Head::Def(id) if g.machine.glue.get() && is_folded(g, v) => {
                Value::Call(*id, spine, Default::default())
            }
            _ => Value::Neutral(*h, spine),
        }
    };
    let record_a = record(a, h1, s1);
    let record_b = record(b, h2, s2);
    let params = |v: &Value| -> Result<Option<Vec<Value>>> {
        let Some(Known::Type(ty)) = type_of(g, v)? else {
            return Ok(None);
        };
        Ok(match force(g, ty)? {
            Value::Data(d, args) if d == *d1 => Some(args.to_vec()),
            _ => None,
        })
    };
    let (Some(pa), Some(pb)) = (params(&record_a)?, params(&record_b)?) else {
        return Ok(None);
    };
    if pa.len() != pb.len() {
        return Ok(None);
    }
    let trail = g.store.meta_trail.borrow().len();
    let tasks: Vec<Task> = pa
        .into_iter()
        .zip(pb)
        .rev()
        .map(|(x, y)| Task::Values(level, x, y))
        .collect();
    if nested(g, || run(g, tasks))? && g.store.meta_trail.borrow().len() > trail {
        note_lossy(g, trail);
        Ok(Some(Task::Values(level, record_a, record_b)))
    } else {
        undo_since(g, trail);
        Ok(None)
    }
}

/// Two calls that reach one record's projection function,
/// `Decidable.holds [?p] r` against `Decidable.holds [p] d` where the second
/// computes on (to `Nat.equal m n`) and the first is stuck: the type's
/// parameters unified, and the records left to the main comparison, which
/// can put them aside until an unknown in the way is solved. So they meet
/// as they did before record eta, when both stopped at the call. The other
/// call may reach the projection by unfolding a step at a time, as in
/// [`one_step_apart`]: `near a b`, defined as `Succ a == b`, computes past
/// `Nat.decEq`'s record to `Nat.equal (Succ a) b`, which has lost the
/// decision, but its unfolding one step has it. Only when a parameter
/// mentions an unknown that this solves, and lossy, as for
/// [`same_field_records`]: one field doesn't determine a record. Without
/// it, `DecEq.sound e` for `e: (m == n) = True` on numbers can't find `m`
/// and `n`.
pub(super) fn same_field_calls(
    g: &Unifier<'_>,
    level: usize,
    a: &Value,
    b: &Value,
) -> Result<Option<Task>> {
    if !matches!(a, Value::Call(..) | Value::Neutral(Head::Meta(_), _))
        || !matches!(b, Value::Call(..) | Value::Neutral(Head::Meta(_), _))
        || !g.machine.glue.get()
    {
        return Ok(None);
    }
    // A solved unknown (`Bool.orElim`'s `?a`, solved as `n == 3`) stands for
    // its solution, which keeps the call.
    let (a, b) = (&force_solved(g, a.clone())?, &force_solved(g, b.clone())?);
    let (Value::Call(i1, s1, _), Value::Call(i2, s2, _)) = (a, b) else {
        return Ok(None);
    };
    if g.attempt.argument_checks.get() > 0 || is_call_field(s1) || is_call_field(s2) {
        return Ok(None);
    }
    let (field, s1, mut other) = match (projection_of(g, *i1), projection_of(g, *i2)) {
        (Some(f), _) => (f, s1, b.clone()),
        (None, Some(f)) => (f, s2, a.clone()),
        (None, None) => return Ok(None),
    };
    let s2 = 'found: {
        for _ in 0..=UNFOLD_STEPS {
            let Value::Call(id, args, _) = &other else {
                return Ok(None);
            };
            if is_call_field(args) {
                return Ok(None);
            }
            if projection_of(g, *id) == Some(field) {
                break 'found args.clone();
            }
            other = unfold_once(g, *id, args.clone())?;
        }
        return Ok(None);
    };
    let np = g.data(field.0).params().len();
    if np == 0
        || s1.len() != np + 1
        || s2.len() != np + 1
        || !(may_mention_meta(s1) || may_mention_meta(&s2))
    {
        return Ok(None);
    }
    let arg = |e: &Elim| match e {
        Elim::App(v, _) => Some(v.clone()),
        _ => None,
    };
    let mut tasks = Vec::new();
    for (x, y) in s1[..np].iter().zip(&s2[..np]).rev() {
        let (Some(x), Some(y)) = (arg(x), arg(y)) else {
            return Ok(None);
        };
        tasks.push(Task::Values(level, x, y));
    }
    let (Some(r1), Some(r2)) = (arg(&s1[np]), arg(&s2[np])) else {
        return Ok(None);
    };
    let trail = g.store.meta_trail.borrow().len();
    if nested(g, || run(g, tasks))? && g.store.meta_trail.borrow().len() > trail {
        note_lossy(g, trail);
        Ok(Some(Task::Values(level, r1, r2)))
    } else {
        undo_since(g, trail);
        Ok(None)
    }
}

/// The record type of `id` and the field it gives, if it is a record's
/// generated projection: one `case` on its last parameter, a value of a
/// type with eta, giving one of the fields.
pub(super) fn projection_of(
    g: &Unifier<'_>,
    id: DefId,
) -> Option<(stitchwort_core::DataId, usize)> {
    let mut body = g.def(id).computing_body()?.strip_loc();
    while let Term::Lam(_, _, b, _) = body {
        body = b.strip_loc();
    }
    match body {
        Term::Case(0, d, branches) if is_eta_type(&g.ev, *d) && branches.len() == 1 => {
            let branch = &branches[0];
            match branch.body.as_deref().map(Term::strip_loc) {
                Some(Term::Var(k)) if *k < branch.names.len() => {
                    Some((*d, branch.names.len() - 1 - k))
                }
                _ => None,
            }
        }
        _ => None,
    }
}

/// An unsolved metavariable against a glued call (`?x` against `invalid r`):
/// solved with the call itself, before anything forces it, so the solution
/// is written as the call ([`rename`]; docs/proposals/folded-calls.md,
/// stage 3). `false` if neither side is such a pair, or if solving fails;
/// [`unify_step`] then goes on as before, with the call unfolded (and
/// tries [`first_order`] too). The solution is the same one up to
/// unfolding, except that a call whose unfolding is a function isn't
/// eta-expanded first; the two are convertible.
pub(super) fn meta_against_call(
    g: &Unifier<'_>,
    level: usize,
    a: &Value,
    b: &Value,
) -> Result<bool> {
    if !g.machine.glue.get()
        || !matches!(a, Value::Call(..) | Value::Neutral(Head::Meta(_), _))
        || !matches!(b, Value::Call(..) | Value::Neutral(Head::Meta(_), _))
    {
        return Ok(false);
    }
    let a = force_solved(g, a.clone())?;
    let b = force_solved(g, b.clone())?;
    let (m, spine, call) = match (&a, &b) {
        (Value::Neutral(Head::Meta(m), spine), call @ Value::Call(..))
        | (call @ Value::Call(..), Value::Neutral(Head::Meta(m), spine))
            if !frozen(g, *m) =>
        {
            (*m, spine, call)
        }
        _ => return Ok(false),
    };
    solve(g, level, m, spine, call)
}
