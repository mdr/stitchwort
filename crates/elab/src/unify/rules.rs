//! The special rules of the unifier: effect rows, divergence, and sums
//! (`plus`), with the rigid-head classification they share.

use super::*;

/// A comparison `CompIn ?e B ≟ T` whose `T` is blocked: a definition stuck on
/// an unknown or a variable, which may yet compute to a `Comp`
/// (docs/proposals/effect-polymorphism.md §5.C.1, step 5). `level` variables
/// are in scope.
#[derive(Clone)]
pub struct RowConstraint {
    pub level: usize,
    pub a: Value,
    pub b: Value,
}

/// [`unify`], except that a row comparison that can't be decided yet is put
/// aside rather than failing: the constraints put aside, if it succeeds.
/// The caller keeps them and retries them later; the term is well typed once
/// they're solved.
#[track_caller]
pub(crate) fn unify_postponing(
    g: &Unifier<'_>,
    level: usize,
    a: &Value,
    b: &Value,
) -> Result<Option<Vec<RowConstraint>>> {
    let postponed = Scoped::set(&g.attempt.postponed, Some(Vec::new()));
    let memo = Scoped::set(&g.attempt.call_memo, None);
    let result = unify(g, level, a, b);
    drop(memo);
    let postponed = postponed.finish().unwrap_or_default();
    Ok(result?.then_some(postponed))
}

/// What a value is at its outermost layer, when no solution of an unknown
/// can change it: it is apart from any value with another head, now and
/// after any unknown is solved. Shared by the row rule (`row_rule`: a type
/// apart from `Comp` makes a row unknown `Empty`) and the instance search
/// (`interfaces::rigidly_distinct`), so the two agree on what is apart
/// (docs/proposals/effect-polymorphism.md §5.C.1).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Rigid {
    /// A data type, applied.
    Data(stitchwort_core::DataId),
    /// A function type.
    Pi,
    /// A sort.
    Sort,
    /// An equation type.
    Eq,
    /// A variable in scope, applied or not: nothing substitutes for it while
    /// the declaration is elaborated, so it never computes.
    Var,
    /// A quotient type, `Quot A R`.
    Quot,
    /// A definition that never unfolds (an opaque primitive such as `Delay`,
    /// or an axiom), applied.
    Opaque(stitchwort_core::DefId),
}

/// The rigid head of `v`, an already forced value, or `None` if it has none
/// (an unknown, a definition stuck on something that may still compute, a
/// constructor, a function, a number, a stuck `Quot.lift`).
pub(crate) fn rigid_head(g: &Ev, v: &Value) -> Option<Rigid> {
    use stitchwort_core::term::QuotForm;
    Some(match v {
        Value::Data(d, _) => Rigid::Data(*d),
        Value::Pi(..) => Rigid::Pi,
        Value::Sort(_) => Rigid::Sort,
        Value::Eq(..) => Rigid::Eq,
        Value::Neutral(Head::Var(_, _, _), _) => Rigid::Var,
        Value::Neutral(Head::Quot(QuotForm::Type, _), spine)
            if spine.len() == QuotForm::Type.arity() =>
        {
            Rigid::Quot
        }
        // A primitive, or an opaque definition whose body is hidden here
        // (docs/proposals/opaque-definitions.md §6.4): it never computes.
        Value::Neutral(Head::Def(d), _) => {
            let def = g.def(*d);
            if stitchwort_core::value::body_seen(g, *d).is_some()
                || def.state() != stitchwort_core::globals::State::Final
            {
                return None;
            }
            Rigid::Opaque(*d)
        }
        _ => return None,
    })
}

/// What design C's rule says about `a ≟ b`, when one side is `CompIn ?e B`
/// for an unsolved row unknown `?e` (docs/proposals/effect-polymorphism.md
/// §5.C.1, D1123, D1124). `CompIn Empty B` is `B`, so `?e := Empty` is
/// always a solution; another exists only when the other side is, or may
/// become, a `Comp`. So:
///
/// - the other side apart from `Comp` (a data type, a function type, a sort,
///   an equation, a type variable, a quotient, an opaque primitive): `?e :=
///   Empty`, then `B ≟ T`;
/// - a `Comp` over a row with at least one ability (its operations headed
///   by `Plus`): `?e := Ops op res`, then `B ≟ A` (the callback is
///   effectful);
/// - `Comp NoOp NoRes A`, written by hand: passed as data, `?e := Empty`;
/// - a definition stuck on something unknown, or a `Comp` whose row is: blocked;
///   put aside under [`unify_postponing`], otherwise no;
/// - a `Delay` (a partial computation): no, as a row variable never stands
///   for `Partial`.
///
/// `None` when the rule doesn't apply: neither side is such a `CompIn`, or the
/// other side is an unknown (the ordinary unifier solves it with the
/// `CompIn` itself, committing nothing about `?e`) or another `CompIn` (the
/// spines are compared, as for any definition).
pub(super) fn row_rule(
    g: &Unifier<'_>,
    level: usize,
    a: &Value,
    b: &Value,
    work: &mut Vec<Task>,
) -> Result<Option<bool>> {
    use stitchwort_core::partial::Primitive;
    use stitchwort_core::registry::Builtin;
    if let Some(answer) = divergence_rule(g, level, a, b, work)? {
        return Ok(Some(answer));
    }
    let Some(comp_in) = g.env.registry().def(Builtin::CompIn) else {
        return Ok(None);
    };
    // `CompIn ?e B`: its row and its result.
    let unknown_row = |v: &Value| -> Result<Option<(Value, Value)>> {
        let Value::Neutral(Head::Def(d), spine) = v else {
            return Ok(None);
        };
        if *d != comp_in || spine.len() != 2 {
            return Ok(None);
        }
        let (Elim::App(row, _), Elim::App(result, _)) = (&spine[0], &spine[1]) else {
            return Ok(None);
        };
        Ok(match force(g, row.clone())? {
            Value::Neutral(Head::Meta(m), _) if !frozen(g, m) => {
                Some((row.clone(), result.clone()))
            }
            _ => None,
        })
    };
    let (row, result, other) = match (unknown_row(a)?, unknown_row(b)?) {
        (Some((row, result)), None) => (row, result, b),
        (None, Some((row, result))) => (row, result, a),
        _ => return Ok(None),
    };
    let is_comp_in = |v: &Value| matches!(v, Value::Neutral(Head::Def(d), _) if *d == comp_in);
    if matches!(other, Value::Neutral(Head::Meta(_), _)) || is_comp_in(other) {
        return Ok(None);
    }
    let (Some(comp), Some(plus), Some(no_op), Some(empty_row)) = (
        g.env.registry().data(Builtin::Comp),
        g.env.registry().data(Builtin::Plus),
        g.env.registry().data(Builtin::NoOp),
        crate::rows::empty_row(&g.ev),
    ) else {
        return Ok(None);
    };
    // Pushed last-first, so the row is solved first.
    let solve_with =
        |work: &mut Vec<Task>, how: &str, row_value: Value, result_ty: Value, other_ty: Value| {
            if crate::trace::rows_on() {
                crate::trace::row_value(g, level, how, &row_value);
            }
            work.push(Task::Values(level, result_ty, other_ty));
            work.push(Task::Values(level, row.clone(), row_value));
        };
    let blocked = |a: &Value, b: &Value| -> bool {
        match g.attempt.postponed.borrow_mut().as_mut() {
            Some(list) => {
                if crate::trace::rows_on() {
                    crate::trace::row_values(g, level, "row comparison postponed", a, b);
                }
                list.push(RowConstraint {
                    level,
                    a: a.clone(),
                    b: b.clone(),
                });
                true
            }
            None => false,
        }
    };
    let apart = match other {
        Value::Data(d, args) if *d == comp && args.len() == 3 => {
            return Ok(Some(match force(g, args[0].clone())? {
                // Effectful: the row is the `Comp`'s.
                Value::Data(p, _) if p == plus => {
                    match crate::rows::ops_row(&g.ev, args[0].clone(), args[1].clone()) {
                        Ok(value) => {
                            solve_with(
                                work,
                                "row settled from an argument's abilities",
                                value,
                                result,
                                args[2].clone(),
                            );
                            true
                        }
                        Err(crate::rows::RowFault::Resource(e)) => return Err(e),
                        // Unreachable: the operations are headed by `Plus`.
                        Err(_) => false,
                    }
                }
                // `Comp NoOp NoRes A`: data.
                Value::Data(n, _) if n == no_op => {
                    solve_with(work, "row settled empty", empty_row, result, other.clone());
                    true
                }
                _ => blocked(a, b),
            }));
        }
        // A partial computation: the tail of a row with abilities is total
        // (a bare `{e}` is a `CompD`, handled by `divergence_rule`).
        Value::Neutral(Head::Def(d), _)
            if g.env.builtins().primitive_id(Primitive::Delay) == Some(*d) =>
        {
            return Ok(Some(false));
        }
        _ => match rigid_head(&g.ev, other) {
            Some(_) => true,
            // A definition, or a `Quot.lift`, stuck on something that may
            // still compute: blocked.
            None if matches!(
                other,
                Value::Neutral(Head::Def(_), _)
                    | Value::Neutral(Head::Quot(stitchwort_core::QuotForm::Lift, _), _)
            ) =>
            {
                false
            }
            // Not a type: the rule has nothing to say.
            None => return Ok(None),
        },
    };
    if apart {
        solve_with(work, "row settled empty", empty_row, result, other.clone());
        return Ok(Some(true));
    }
    Ok(Some(blocked(a, b)))
}

/// The rule for `CompD ?d E B ≟ T`, a computation type in a bare row whose
/// divergence is still unknown (docs/proposals/partial-stage-3.md §2.3,
/// D1213). `CompD Total E B` is `CompIn E B`, and `CompD MayDiverge E B` is
/// `Delay (rowOp E) (rowRes E) B`. So:
///
/// - a `Delay` (a partial callback or result): `?d := MayDiverge`, and `E`
///   is the `Delay`'s row, read as the `Comp` rule reads one;
/// - a type apart from `Delay` (a `Comp`, a `CompIn`, a data type, a
///   function type, …): `?d := Total`, then the comparison again, where the
///   row rule for `CompIn` settles `E`;
/// - a definition stuck on something unknown: blocked, as for `CompIn`.
///
/// `None` when it doesn't apply: neither side is such a `CompD`, or the
/// other side is an unknown or another `CompD`.
pub(super) fn divergence_rule(
    g: &Unifier<'_>,
    level: usize,
    a: &Value,
    b: &Value,
    work: &mut Vec<Task>,
) -> Result<Option<bool>> {
    use stitchwort_core::partial::Primitive;
    use stitchwort_core::registry::Builtin;
    let Some(comp_d) = g.env.registry().def(Builtin::CompD) else {
        return Ok(None);
    };
    let is_comp_d = |v: &Value| matches!(v, Value::Neutral(Head::Def(d), _) if *d == comp_d);
    // `CompD ?d E B`: its divergence, row and result.
    let unknown = |v: &Value| -> Result<Option<(Value, Value, Value)>> {
        let Value::Neutral(Head::Def(d), spine) = v else {
            return Ok(None);
        };
        if *d != comp_d || spine.len() != 3 {
            return Ok(None);
        }
        let (Elim::App(div, _), Elim::App(row, _), Elim::App(result, _)) =
            (&spine[0], &spine[1], &spine[2])
        else {
            return Ok(None);
        };
        Ok(match force(g, div.clone())? {
            Value::Neutral(Head::Meta(m), _) if !frozen(g, m) => {
                Some((div.clone(), row.clone(), result.clone()))
            }
            _ => None,
        })
    };
    let (div, row, result, other) = match (unknown(a)?, unknown(b)?) {
        (Some((d, r, t)), None) => (d, r, t, b),
        (None, Some((d, r, t))) => (d, r, t, a),
        (None, None) => {
            // A stuck `CompD`: its divergence is a variable.
            if is_comp_d(a) != is_comp_d(b) {
                g.attempt.note_rigid_divergence();
            }
            return Ok(None);
        }
        _ => return Ok(None),
    };
    if matches!(other, Value::Neutral(Head::Meta(_), _)) || is_comp_d(other) {
        return Ok(None);
    }
    let (Some((dd, total)), Some((_, may)), Some(plus), Some(no_op), Some(row_op), Some(empty)) = (
        g.env.registry().ctor(Builtin::DivTotal),
        g.env.registry().ctor(Builtin::DivMay),
        g.env.registry().data(Builtin::Plus),
        g.env.registry().data(Builtin::NoOp),
        g.env.registry().def(Builtin::RowOp),
        crate::rows::empty_row(&g.ev),
    ) else {
        return Ok(None);
    };
    let blocked = || -> bool {
        match g.attempt.postponed.borrow_mut().as_mut() {
            Some(list) => {
                list.push(RowConstraint {
                    level,
                    a: a.clone(),
                    b: b.clone(),
                });
                true
            }
            None => false,
        }
    };
    let delay = g.env.builtins().primitive_id(Primitive::Delay);
    if let Value::Neutral(Head::Def(d), spine) = other
        && Some(*d) == delay
    {
        let (Some(Elim::App(op, _)), Some(Elim::App(res, _)), Some(Elim::App(t, _))) =
            (spine.first(), spine.get(1), spine.get(2))
        else {
            return Ok(Some(false));
        };
        // The partial computation's row, as an `Effects`.
        let row_value = match force(g, op.clone())? {
            Value::Data(p, _) if p == plus => {
                match crate::rows::ops_row(&g.ev, op.clone(), res.clone()) {
                    Ok(value) => value,
                    Err(crate::rows::RowFault::Resource(e)) => return Err(e),
                    Err(_) => return Ok(Some(false)),
                }
            }
            Value::Data(n, _) if n == no_op => empty,
            Value::Neutral(Head::Def(id), tail) if id == row_op && tail.len() == 1 => {
                match &tail[0] {
                    Elim::App(x, _) => x.clone(),
                    _ => return Ok(Some(false)),
                }
            }
            _ => return Ok(Some(blocked())),
        };
        // Pushed last-first: the divergence, then the row, then the result.
        work.push(Task::Values(level, result, t.clone()));
        work.push(Task::Values(level, row, row_value));
        work.push(Task::Values(
            level,
            div,
            Value::Ctor(dd, may, Vec::new().into()),
        ));
        return Ok(Some(true));
    }
    let settled = rigid_head(&g.ev, other).is_some()
        || matches!(other, Value::Neutral(Head::Def(d), _)
            if Some(*d) == g.env.registry().def(Builtin::CompIn));
    if !settled {
        return Ok(match other {
            Value::Neutral(Head::Def(_), _)
            | Value::Neutral(Head::Quot(stitchwort_core::QuotForm::Lift, _), _) => Some(blocked()),
            _ => None,
        });
    }
    // Total: then compared again, as `CompIn E B`.
    let Some(comp_in) = g.env.registry().def(Builtin::CompIn) else {
        return Ok(None);
    };
    let comp_in = Value::Neutral(Head::Def(comp_in), Default::default());
    let comp_in = stitchwort_core::value::apply(g, comp_in, row)?;
    let comp_in = stitchwort_core::value::apply(g, comp_in, result)?;
    work.push(Task::Values(level, comp_in, other.clone()));
    work.push(Task::Values(
        level,
        div,
        Value::Ctor(dd, total, Vec::new().into()),
    ));
    Ok(Some(true))
}

/// The rules of `+` read backwards (SW-896; docs/proposals/nat-add-recursion.md
/// §10), for a sum stuck on an unknown: `a + ?m ≟ T`, or `?m + a ≟ T`, where
/// `a` mentions no unknown and `?m` is unsolved and applied to distinct
/// variables. `a` is then stuck for good (it's no number or constructor, or
/// the sum would have computed, and no solution can make it one), so `a + M`
/// is a `Succ` exactly when `M` is (R4, or R2 for `?m + a`), is `a` exactly
/// when `M` is `Zero` (R3, R1), and is otherwise a sum stuck on `M`. So:
///
/// - `T` is `k + a`, `k > 0`: `?m := k` (R4 `k` times, then R3);
/// - `T` is `k + t`, `k > 0`, and `t` doesn't mention `?m`: `?m := k + ?m'`
///   for a new `?m'`, then `a + ?m' ≟ t` (the one way to peel `k` `Succ`s);
/// - anything else (a number, another sum, a stuck call): `None`, and the
///   comparison goes on as before.
///
/// Every solution has that shape, so the rule chooses nothing a solution
/// could avoid; the kernel checks the result as always. `None` too when
/// the rule doesn't apply: the rules of `+` aren't bound, neither side is
/// such a sum, or the other side is an unknown (solved with the sum itself).
///
/// `a + ?m ≟ a` on its own, with no `Succ` to peel, is left alone, though
/// `?m := Zero` is its one solution: `rewrite` finds occurrences by
/// unification, and `Nat.powAdd 10 k _` would then find `Nat.pow 10 k` as
/// `Nat.pow 10 (k + 0)`, which no sum matched before `+` computed on its
/// second argument (2025 day 2's `multiplierSucc`). What the rule does
/// match, `a + ?m` against `k + a` or `Succ (a + t)`, is what matched as
/// written then (`x + 1` was stuck).
pub(super) fn plus_rule(
    g: &Unifier<'_>,
    level: usize,
    a: &Value,
    b: &Value,
    work: &mut Vec<Task>,
) -> Result<Option<bool>> {
    let Some(add) = g.env.builtins().nat_add_rule else {
        return Ok(None);
    };
    if let Some(sum) = stuck_sum(g, level, add, a)?
        && let Some(answer) = plus_rule_with(g, level, add, sum, b, work)?
    {
        return Ok(Some(answer));
    }
    match stuck_sum(g, level, add, b)? {
        Some(sum) => plus_rule_with(g, level, add, sum, a, work),
        None => Ok(None),
    }
}

/// Whether [`unify_abbreviation`] applies to `a` and `b`.
pub(crate) fn abbreviation_meets(g: &Unifier<'_>, a: &Value, b: &Value) -> Result<bool> {
    Ok(meeting(g, a, b, true)?.is_some())
}

/// A sum stuck on an unknown, as [`plus_rule`] takes it apart.
pub(super) struct StuckSum {
    /// The side that mentions no unknown.
    known: Value,
    /// Whether the unknown is the first summand (`?m + a`).
    unknown_first: bool,
    m: usize,
    spine: Spine,
}

/// `v`, an already forced value, as a [`StuckSum`] of `add`, if it is one.
pub(super) fn stuck_sum(
    g: &Unifier<'_>,
    level: usize,
    add: DefId,
    v: &Value,
) -> Result<Option<StuckSum>> {
    let Value::Neutral(Head::Def(d), spine) = v else {
        return Ok(None);
    };
    let [Elim::App(x, Icit::Explicit), Elim::App(y, Icit::Explicit)] = &spine[..] else {
        return Ok(None);
    };
    if *d != add {
        return Ok(None);
    }
    let unknown = |v: &Value| -> Result<Option<(usize, Spine)>> {
        Ok(match force(g, v.clone())? {
            Value::Neutral(Head::Meta(m), s) if !frozen(g, m) && distinct_variables(g, &s)? => {
                Some((m, s))
            }
            _ => None,
        })
    };
    let (known, unknown_first, (m, spine)) = match (unknown(x)?, unknown(y)?) {
        (None, Some(u)) => (x, false, u),
        (Some(u), None) => (y, true, u),
        _ => return Ok(None),
    };
    if mentions_unknown(g, level, known)? {
        return Ok(None);
    }
    Ok(Some(StuckSum {
        known: known.clone(),
        unknown_first,
        m,
        spine,
    }))
}

/// [`plus_rule`] for `sum ≟ other`.
pub(super) fn plus_rule_with(
    g: &Unifier<'_>,
    level: usize,
    add: DefId,
    sum: StuckSum,
    other: &Value,
    work: &mut Vec<Task>,
) -> Result<Option<bool>> {
    if matches!(other, Value::Neutral(Head::Meta(_), _)) {
        return Ok(None);
    }
    // `x1 … xn => body`, for the unknown's spine.
    let solve_with = |body: Term| -> Result<()> {
        let mut solution = body;
        for elim in sum.spine.iter().rev() {
            let Elim::App(_, icit) = elim else {
                unreachable!("distinct variables are applications")
            };
            solution = Term::Lam("x".into(), *icit, Rc::new(solution), ProofMark::Unknown);
        }
        let value = eval(g, &[], &solution)?;
        if crate::trace::unify_on() {
            crate::trace::solved(g, level, sum.m, &value);
        }
        g.store.solve_meta(sum.m, value);
        Ok(())
    };
    let (k, rest) = native::view(g, other)?;
    match rest {
        // `k + a`: `?m := k`.
        Some(t) if k != BigUint::ZERO && conv(g, level, &sum.known, &t)? => {
            solve_with(Term::Nat(Rc::new(k)))?;
            Ok(Some(true))
        }
        // `k + t`: `?m := k + ?m'`, then `a + ?m' ≟ t`.
        Some(t) if k != BigUint::ZERO => {
            if mentions_meta(g, level, sum.m, &t)? {
                return Ok(None);
            }
            let span = g.store.metas.borrow()[sum.m].span;
            let fresh = g.store.new_meta(span);
            let n = sum.spine.len();
            let mut applied = Term::Meta(fresh);
            for (i, elim) in sum.spine.iter().enumerate() {
                let Elim::App(_, icit) = elim else {
                    unreachable!("distinct variables are applications")
                };
                applied = Term::app_icit(applied, Term::Var(n - 1 - i), *icit);
            }
            solve_with(native::nat_add_term(g, &k, applied))?;
            let fresh = Value::Neutral(Head::Meta(fresh), sum.spine.clone());
            let smaller = if sum.unknown_first {
                nat_add::call(add, fresh, sum.known)
            } else {
                nat_add::call(add, sum.known, fresh)
            };
            work.push(Task::Values(level, smaller, t));
            Ok(Some(true))
        }
        _ => Ok(None),
    }
}

/// Whether `spine` is distinct variables, as a pattern's is.
pub(super) fn distinct_variables(g: &Ev, spine: &[Elim]) -> Result<bool> {
    let mut seen = HashSet::default();
    for elim in spine {
        let Elim::App(v, _) = elim else {
            return Ok(false);
        };
        match force(g, v.clone())? {
            Value::Neutral(Head::Var(l, _, _), s) if s.is_empty() && seen.insert(l) => {}
            _ => return Ok(false),
        }
    }
    Ok(true)
}

/// The most nodes [`mentions_unknown`] reads back before giving up.
pub(super) const KNOWN_CAP: u64 = 4096;

/// Whether `v` may mention an unknown: read back, it has one, or it's too
/// large to tell cheaply.
pub(super) fn mentions_unknown(g: &Ev, level: usize, v: &Value) -> Result<bool> {
    Ok(match quote_at_most(g, level, v, KNOWN_CAP)? {
        Some(t) => t.subterms().any(|(t, _)| matches!(t, Term::Meta(_))),
        None => true,
    })
}

/// Whether `v` mentions unknown `m`, through the solutions of others too.
pub(super) fn mentions_meta(g: &Unifier<'_>, level: usize, m: usize, v: &Value) -> Result<bool> {
    let renaming: HashMap<usize, usize> = (0..level).map(|l| (l, l)).collect();
    Ok(settle(rename(g, m, &renaming, level, level, v, true))?.is_none())
}
