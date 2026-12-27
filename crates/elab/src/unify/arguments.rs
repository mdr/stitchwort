//! Unifying calls through the arguments their metavariables stand for: solving by
//! unknown arguments, eta rules for functions, and the entry points that wait
//! on helpers or postpone a comparison.

use super::*;
use stitchwort_core::registry::Builtin;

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

/// What [`unify_by_unknown_arguments`] finds.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum ByUnknown {
    Same,
    /// [`unify_solving_arguments`] finds the two different.
    Different,
    /// It isn't for these two to say.
    Unasked,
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
) -> Result<ByUnknown> {
    by_unknown_arguments(g, level, a, b, false, at)
}

/// [`unify_by_unknown_arguments`] where an argument is an unknown thunk
/// written out as a lambda, `x => widenIn … (?service x)`, which counts as
/// `?service`: `Steps ?rule (x => widenIn … (?service x))` against
/// `Steps Any (() => widenIn … (counted id))`. A thunk passed where its row
/// lists its abilities in another form is written so (`crate::effects::coerce`),
/// and errors show it as `x => ?service x`. [`ByUnknown::Unasked`] if there is
/// no such argument.
pub(crate) fn unify_by_unknown_thunks(
    g: &Unifier<'_>,
    level: usize,
    a: &Value,
    b: &Value,
    at: &'static std::panic::Location<'static>,
) -> Result<ByUnknown> {
    by_unknown_arguments(g, level, a, b, true, at)
}

/// What moves a computation, its last argument, into another row.
const MOVES: [Builtin; 6] = [
    Builtin::Translate,
    Builtin::TranslateD,
    Builtin::WidenIn,
    Builtin::LiftIn,
    Builtin::Lift,
    Builtin::LiftD,
];

/// The unknown `?m …` that `arg`, `x => ?m … x`, writes out as a lambda,
/// its computation perhaps moved into another row.
fn unknown_written_out(g: &Unifier<'_>, level: usize, arg: &Value) -> Result<Option<Value>> {
    let Value::Lam(_, _, closure, _) = force_solved(g, arg.clone())? else {
        return Ok(None);
    };
    let registry = g.env.registry();
    let moves = |id| (MOVES.iter()).any(|&b| registry.is_def(b, id));
    let mut body = force_solved(g, closure.apply(g, Value::var_unmarked(level))?)?;
    while let Value::Call(id, spine, _) = &body {
        // `translate … m computation`, as the others.
        let (true, Some(Elim::App(moved, _))) = (moves(*id), spine.last()) else {
            return Ok(None);
        };
        body = force_solved(g, moved.clone())?;
    }
    let Value::Neutral(head @ Head::Meta(_), spine) = body else {
        return Ok(None);
    };
    let Some((Elim::App(last, _), before)) = spine.split_last() else {
        return Ok(None);
    };
    let innermost = matches!(
        force_solved(g, last.clone())?,
        Value::Neutral(Head::Var(v, _, _), s) if v == level && s.is_empty()
    );
    Ok(innermost.then(|| Value::Neutral(head, before.iter().cloned().collect())))
}

fn by_unknown_arguments(
    g: &Unifier<'_>,
    level: usize,
    a: &Value,
    b: &Value,
    written_out: bool,
    at: &'static std::panic::Location<'static>,
) -> Result<ByUnknown> {
    let (Value::Call(i1, s1, _), Value::Call(i2, s2, _)) = (a, b) else {
        return Ok(ByUnknown::Unasked);
    };
    if i1 != i2 {
        return Ok(ByUnknown::Unasked);
    }
    if s1.len() != s2.len() {
        return Ok(ByUnknown::Unasked);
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
        let unit = g.env.registry().data(Builtin::UnitType);
        Ok(matches!(force(g, (*domain).clone())?, Value::Data(d, _) if Some(d) == unit))
    };
    let mut whole = HashSet::default();
    let mut against_known = false;
    let mut against_lambda = false;
    let mut data_against_known = false;
    let mut any_written_out = false;
    let mut as_unknown = |arg: &Value| -> Result<Value> {
        if written_out
            && let Some(contracted) = unknown_written_out(g, level, arg)?
            && let Some(m) = unknown(&contracted)?
            && thunk(&contracted, m)?
        {
            any_written_out = true;
            return Ok(contracted);
        }
        Ok(arg.clone())
    };
    for pair in s1.iter().zip(s2.iter()) {
        if let (Elim::App(x, _), Elim::App(y, _)) = pair {
            let (x, y) = (&as_unknown(x)?, &as_unknown(y)?);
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
    if !against_known
        || (against_lambda && !data_against_known)
        || (written_out && !any_written_out)
    {
        return Ok(ByUnknown::Unasked);
    }
    let trail = g.store.meta_trail.borrow().len();
    let same = unify_solving_arguments_at(g, level, a, b, at)?;
    let only_whole = g.store.meta_trail.borrow()[trail..]
        .iter()
        .all(|(m, _)| whole.contains(m));
    if same && only_whole {
        return Ok(ByUnknown::Same);
    }
    undo_since(g, trail);
    Ok(if same {
        ByUnknown::Unasked
    } else {
        ByUnknown::Different
    })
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
