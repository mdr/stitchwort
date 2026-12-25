//! Unifying calls through the arguments their metavariables stand for: solving by
//! unknown arguments, eta rules for functions, and the entry points that wait
//! on helpers or postpone a comparison.

use super::*;

/// [`unify`], except that two calls of the same definition whose arguments
/// unify only by solving metavariables are equal with those solutions,
/// rather than compared by their unfoldings. `List.sumBy xs ?f` with an
/// unknown `Add` dictionary unfolds to a fold stuck on that dictionary, so
/// only its arguments can say `?f` is the function `List.sumBy xs g` has.
#[track_caller]
pub(crate) fn unify_solving_arguments(
    g: &Unifier<'_>,
    level: usize,
    a: &Value,
    b: &Value,
) -> Result<bool> {
    unify_solving_arguments_at(g, level, a, b, std::panic::Location::caller())
}

/// [`unify_solving_arguments`] with the location to count it at, for a
/// caller that reaches this through a closure.
pub(crate) fn unify_solving_arguments_at(
    g: &Unifier<'_>,
    level: usize,
    a: &Value,
    b: &Value,
    at: &'static std::panic::Location<'static>,
) -> Result<bool> {
    let _solving = ScopedCell::set(&g.attempt.solving_arguments, true);
    let _memo = Scoped::set(&g.attempt.call_memo, None);
    unify_at(g, level, a, b, at)
}

/// [`unify_solving_arguments`], also for a call against one of another
/// definition that unfolds to a call of the first, whatever the two compute
/// to ([`one_step_apart`]). For a caller whose other comparisons have all
/// failed, since a call can be equal to another without equal arguments.
///
/// Not if that solves an implicit whose type is an interface and which isn't
/// `auto`: one that nothing else in the call fixes is reported, with the
/// advice to declare it `[auto …]`.
#[track_caller]
pub(crate) fn unify_equal_arguments(
    g: &Unifier<'_>,
    level: usize,
    a: &Value,
    b: &Value,
) -> Result<bool> {
    let _equal = ScopedCell::set(&g.attempt.equal_arguments, true);
    let trail = g.store.meta_trail.borrow().len();
    if !unify_solving_arguments(g, level, a, b)? {
        return Ok(false);
    }
    let dictionaries: Vec<usize> = (solved_since(g, trail).iter().copied())
        .filter(|m| g.store.meta_instance(*m).is_some())
        .collect();
    only_auto_arguments(g, &dictionaries)
}

/// Whether `a` and `b`, two calls of the same definition, are equal by
/// their arguments, solving only unknowns that stand for whole arguments
/// of either call (`?doc`, perhaps applied to the variables in scope), at
/// least one of them against an argument that isn't an unknown:
/// `Lays ?doc indent place` against `Lays (Nest 2 x) indent place`. For a
/// caller whose plain comparison ([`unify`]) of the two failed: an unknown
/// that blocks one call's unfolding while the other's computes can't be
/// solved by comparing the unfoldings, but the arguments say what it is.
/// Nothing is solved if it fails, or if making the arguments equal would
/// solve any other unknown (a helper's, inside a function argument, say):
/// [`unify_solving_arguments`] in general can choose a solution that a
/// later comparison rejects where the unfoldings would have agreed. `at` is
/// where its comparison is counted, passed by the wrapper that asked for it.
pub(crate) fn unify_by_unknown_arguments(
    g: &Unifier<'_>,
    level: usize,
    a: &Value,
    b: &Value,
    at: &'static std::panic::Location<'static>,
) -> Result<bool> {
    let (Value::Call(i1, s1, _), Value::Call(i2, s2, _)) = (a, b) else {
        return Ok(false);
    };
    if i1 != i2 {
        return Ok(false);
    }
    if s1.len() != s2.len() {
        return Ok(false);
    }
    let unknown = |arg: &Value| -> Result<Option<usize>> {
        Ok(match force_solved(g, arg.clone())? {
            Value::Neutral(Head::Meta(m), _) if !frozen(g, m) => Some(m),
            _ => None,
        })
    };
    // Whether an unknown applied to the variables in scope where it was
    // made has a type that is data: neither a function nor a type.
    let of_data = |arg: &Value, m: usize| -> Result<bool> {
        let Value::Neutral(_, spine) = force_solved(g, arg.clone())? else {
            return Ok(false);
        };
        let ty = g.store.metas.borrow()[m].ty.clone();
        Ok(match ty {
            Some((ty, scope)) if scope == spine.len() => {
                !matches!(force(g, ty)?, Value::Pi(..) | Value::Sort(..))
            }
            _ => false,
        })
    };
    // Whether an unknown applied to the variables in scope where it was
    // made is a thunk: a function of `()`, as a parser is.
    let thunk = |arg: &Value, m: usize| -> Result<bool> {
        let Value::Neutral(_, spine) = force_solved(g, arg.clone())? else {
            return Ok(false);
        };
        let ty = g.store.metas.borrow()[m].ty.clone();
        let Some((ty, _)) = ty.filter(|(_, scope)| *scope == spine.len()) else {
            return Ok(false);
        };
        let Value::Pi(_, _, domain, _, _) = force(g, ty)? else {
            return Ok(false);
        };
        let unit = g
            .env
            .registry()
            .data(stitchwort_core::registry::Builtin::UnitType);
        Ok(matches!(force(g, (*domain).clone())?, Value::Data(d, _) if Some(d) == unit))
    };
    let mut whole = HashSet::default();
    let mut against_known = false;
    let mut against_lambda = false;
    let mut data_against_known = false;
    for pair in s1.iter().zip(s2.iter()) {
        if let (Elim::App(x, _), Elim::App(y, _)) = pair {
            match (unknown(x)?, unknown(y)?) {
                (Some(m), None) | (None, Some(m)) => {
                    whole.insert(m);
                    let (unknown_arg, known) = if unknown(x)?.is_some() {
                        (x, y)
                    } else {
                        (y, x)
                    };
                    if matches!(force(g, known.clone())?, Value::Lam(..))
                        && !thunk(unknown_arg, m)?
                        && !eta_function(g, level, known)?
                    {
                        against_lambda = true;
                    } else {
                        against_known = true;
                        data_against_known |= of_data(unknown_arg, m)?;
                    }
                }
                (Some(m), Some(n)) => {
                    whole.insert(m);
                    whole.insert(n);
                }
                (None, None) => {}
            }
        }
    }
    // An unknown function (a parser, a spec) facing a lambda is usually
    // settled by more than one argument, and the elaborator has its own
    // order for those; so it is solved with that lambda here only when an
    // unknown that is data, not a function or a type, faces a known
    // argument too: `HangLays kinds ?doc indent pre ?post` against
    // `HangLays kinds BreakParent indent pre (place hang => …)`, where
    // `?doc` blocks the unfolding. A thunk facing `() => …` counts as
    // facing a known argument: it takes nothing the call could supply, so
    // only its body, which the lambda gives whole, is left to settle, and
    // `Parse.Follows ?same ?alike ?p ?q` against two parsers written
    // `() => …` has no data unknown to wait for. A lambda that only applies
    // a known function to its variables (`x y => SameNat x y`) is that
    // function, and counts as a known argument too.
    if !against_known || (against_lambda && !data_against_known) {
        return Ok(false);
    }
    let trail = g.store.meta_trail.borrow().len();
    let same = unify_solving_arguments_at(g, level, a, b, at)?;
    let only_whole = g.store.meta_trail.borrow()[trail..]
        .iter()
        .all(|(m, _)| whole.contains(m));
    if same && only_whole {
        return Ok(true);
    }
    undo_since(g, trail);
    Ok(false)
}

/// Whether `value`, with `level` variables in scope, is a lambda that
/// eta-contracts to a function that isn't one: `x y => SameNat x y`, which
/// is `SameNat`. Only a body that ends by applying something to the
/// innermost variable is read back to check the rest.
pub(super) fn eta_function(g: &Ev, level: usize, value: &Value) -> Result<bool> {
    let mut body = force_solved(g, value.clone())?;
    let mut depth = 0;
    while let Value::Lam(_, _, closure, _) = body {
        body = force_solved(g, closure.apply(g, Value::var_unmarked(level + depth))?)?;
        depth += 1;
    }
    // An unknown at the head (`x => ?f x`) is no known function.
    let spine = match &body {
        Value::Neutral(Head::Meta(_), _) => return Ok(false),
        Value::Neutral(_, spine) | Value::Call(_, spine, _) => spine,
        _ => return Ok(false),
    };
    let Some(Elim::App(last, _)) = spine.iter().last() else {
        return Ok(false);
    };
    let innermost = depth > 0
        && matches!(
            force_solved(g, last.clone())?,
            Value::Neutral(Head::Var(v, _, _), s) if v == level + depth - 1 && s.is_empty()
        );
    if !innermost {
        return Ok(false);
    }
    // A value too large to read back is no known function, not an error:
    // the comparison goes on to fail as it would without this check. Running
    // out of steps, stack or time stays an error.
    let budget = &g.machine.budget;
    let ran_out_in = budget.take_ran_out_in();
    budget.set_ran_out_in(ran_out_in);
    let too_large = budget.take_too_large();
    budget.set_too_large(too_large);
    let term = match crate::check::quote_folded(g, level, value) {
        Ok(term) => term,
        Err(ResourceError::Size(_)) if budget.exhausted().is_none() => {
            budget.take_too_large();
            budget.set_too_large(too_large);
            budget.take_ran_out_in();
            budget.set_ran_out_in(ran_out_in);
            return Ok(false);
        }
        Err(e) => return Err(e),
    };
    let Some(contracted) = eta_contract(g, &term)? else {
        return Ok(false);
    };
    // As bare, the function counts only if it isn't itself a lambda once
    // unfolded: `x y => Flip r x y` is `Flip r`, which unfolds to one.
    let env: Vec<Value> = (0..level).map(Value::var_unmarked).collect();
    Ok(!matches!(
        force(g, eval(g, &env, &contracted)?)?,
        Value::Lam(..)
    ))
}

/// `t` eta-contracted, if it is a lambda that only applies a function to
/// its variables (`x y => f x y` is `f`), where `f` mentions none of them.
pub(crate) fn eta_contract(g: &Ev, t: &Term) -> Result<Option<Term>> {
    let Term::Lam(_, icit, body, _) = t.strip_loc() else {
        return Ok(None);
    };
    let inner = eta_contract(g, body)?;
    let body = inner.as_ref().unwrap_or(body);
    if let Term::App(f, a, applied) = body.strip_loc()
        && applied == icit
        && matches!(a.strip_loc(), Term::Var(0))
        && !f.mentions(0)
    {
        return Ok(Some(f.instantiate_var(g, 0)?));
    }
    Ok(None)
}

/// [`unify`], except that a helper's frozen metavariable in `awaited` (a
/// `match` or local definition not lifted yet) is taken as equal to
/// whatever it is compared with. If that succeeds, the comparison holds only
/// once the helpers are lifted: the caller compares again then.
#[track_caller]
pub(crate) fn unify_awaiting_helpers(
    g: &Unifier<'_>,
    level: usize,
    a: &Value,
    b: &Value,
    awaited: HashSet<usize>,
) -> Result<bool> {
    let _awaited = Scoped::set(&g.attempt.awaited_helpers, Some(awaited));
    let _memo = Scoped::set(&g.attempt.call_memo, None);
    unify(g, level, a, b)
}

/// Whether `m` is a helper's frozen metavariable that
/// [`unify_awaiting_helpers`] is taking as equal to anything.
pub(super) fn awaited_helper(g: &Unifier<'_>, m: usize) -> bool {
    g.attempt
        .awaited_helpers
        .borrow()
        .as_ref()
        .is_some_and(|set| set.contains(&m))
}
