//! Pattern unification: solving a metavariable applied to distinct
//! variables, by renaming the right-hand side into the metavariable's scope,
//! and pruning what it can't mention.

use super::*;
use stitchwort_core::Sort;
use stitchwort_core::registry::Builtin;

/// Why a solution couldn't be built: there isn't one of the right shape, or
/// it ran out of resources finding out.
pub(super) enum Fail {
    No,
    Out(ResourceError),
}

impl From<ResourceError> for Fail {
    fn from(e: ResourceError) -> Fail {
        Fail::Out(e)
    }
}

/// `Ok(Some(x))`, `Ok(None)` for no, or the resource error.
pub(super) fn settle<T>(r: std::result::Result<T, Fail>) -> Result<Option<T>> {
    match r {
        Ok(x) => Ok(Some(x)),
        Err(Fail::No) => Ok(None),
        Err(Fail::Out(e)) => Err(e),
    }
}

/// Solves `?m spine = rhs`, where the spine must be distinct variables (a
/// "pattern"). The solution is `x1 … xn => rhs`, with the spine's variables
/// renamed to the lambda's parameters.
pub(super) fn solve(
    g: &Unifier<'_>,
    level: usize,
    m: usize,
    spine: &[Elim],
    rhs: &Value,
) -> Result<bool> {
    let mut renaming = HashMap::default();
    let mut repeated = Vec::new();
    // The spine's variables in order, each with its position.
    let mut variables = Vec::new();
    let mut icits = Vec::new();
    // An `auto` argument's unknown proof, inside a lambda that's been
    // applied to a term (`(t => c % 7) (f x)`), has that term in its spine.
    // When its statement doesn't depend on that position, a solution may
    // simply not mention it (SW-323).
    let ignorable = g.store.meta_ignorable(m);
    for elim in spine {
        match elim {
            Elim::App(arg, icit) => match force(g, arg.clone())? {
                Value::Neutral(Head::Var(l, _, _), s) if s.is_empty() => {
                    if renaming.insert(l, icits.len()).is_some() {
                        repeated.push(l);
                    }
                    variables.push((icits.len(), l));
                    icits.push(*icit);
                }
                _ if ignorable
                    .as_ref()
                    .is_some_and(|i| i.get(icits.len()) == Some(&true)) =>
                {
                    icits.push(*icit);
                }
                // The only value of its type (`()`, say): the solution
                // ignores it, so `?t () = f x` gives `?t := _ => f x`.
                Value::Ctor(d, _, fields) if fields.is_empty() && has_one_value(g, d) => {
                    icits.push(*icit);
                }
                _ if g.attempt.abstracting.get() => {
                    return solve_abstracting(g, level, m, spine, rhs);
                }
                _ => return Ok(false),
            },
            Elim::J { .. } | Elim::Proj(..) => return Ok(false),
        }
    }
    // A variable given twice (`?m x t x`: a proof's unknown, applied to every
    // variable in scope, inside a lambda applied to a variable already in
    // scope) is a solution only if the other side doesn't mention it: with
    // `?m x x = x` there are two solutions (`a b => a` and `a b => b`), so
    // neither is chosen, but with `?m x x = p`, `a b => p` is the one.
    // Unless, as a caller's last resort, each is once in the unknown's own
    // scope and once an argument given to it, when the argument is the one
    // meant ([`arguments_over_scope`]).
    let read = match arguments_over_scope(g, level, m, &variables, &repeated, rhs)? {
        Some(hidden) => {
            for l in hidden {
                renaming.remove(&l);
            }
            true
        }
        None => {
            for l in repeated {
                renaming.remove(&l);
            }
            false
        }
    };
    // Else rows solved one by the other triple with each (SW-7643).
    let flat = crate::rows::flat_row(g, rhs)?;
    let rhs = flat.as_ref().unwrap_or(rhs);
    let dom = icits.len();
    let renamed = match crate::rows::open_end(g, level, rhs)? {
        Some((row, end)) => rename_row(g, m, &mut renaming, dom, level, &row, &end),
        None => rename(g, m, &renaming, dom, level, rhs, false),
    };
    let Some(mut solution) = settle(renamed)? else {
        return Ok(false);
    };
    if read {
        g.attempt.read_an_argument.set(true);
    }
    let explicit = icits.iter().all(|icit| *icit == Icit::Explicit);
    let shared =
        (explicit && crate::leaf_types::plain_and_closed(&solution)).then(|| solution.clone());
    let make = || {
        let x: stitchwort_core::Name = "x".into();
        for icit in icits.into_iter().rev() {
            solution = Term::Lam(x.clone(), icit, Rc::new(solution), ProofMark::Unknown);
        }
        eval(g, &[], &solution)
    };
    let value = match shared {
        Some(ty) => g.store.shared_solution(dom, &ty, make)?,
        None => make()?,
    };
    if crate::trace::unify_on() {
        crate::trace::solved(g, level, m, &value);
    }
    g.store.solve_meta(m, value);
    Ok(true)
}

/// [`rename`] of a row that ends in the unknown `end`, for which `row` has the
/// variable `level`: `(r => row) end`. A row mentions its end three times, and
/// one solved by a row that ends in another unknown, and so on, was computed 3ⁿ
/// times wherever the first was looked at (SW-7643). So it is computed once.
#[inline(never)]
fn rename_row(
    g: &Unifier<'_>,
    m: usize,
    renaming: &mut HashMap<usize, usize>,
    dom: usize,
    level: usize,
    row: &Value,
    end: &Value,
) -> Renamed<Term> {
    let end = rename(g, m, renaming, dom, level, end, false)?;
    renaming.insert(level, dom);
    let row = rename(g, m, renaming, dom + 1, level + 1, row, false);
    renaming.remove(&level);
    let made = Term::Lam(
        "r".into(),
        Icit::Explicit,
        Rc::new(row?),
        ProofMark::Unknown,
    );
    Ok(Term::app(made, end))
}

/// For [`solve`] under [`unify_reading_arguments`], of `?m spine = rhs`
/// whose spine's `variables` (each with its position) have `repeated` ones:
/// whether every repeated variable is
/// there exactly twice, once in the scope `?m` was made in and once as an
/// argument it was then applied to, as the `_` in `lemma key _ (h key)` is
/// with `h key: ∀ (other: k) => cost key other ≤ 10` for the parameter
/// `∀ (other: k) => f key other ≤ bound`: `?f … key … key other`. Each
/// occurrence of `key` on the other side could be either, so there are
/// several solutions; the one taken reads every occurrence as the argument
/// (`?f := … a b => cost a b`, not `… a b => cost key b`). It is the one a
/// function-valued `_` is written for, and the only one that doesn't
/// depend on which `key` the call happened to be made at.
///
/// That solution replaces a variable `x` of the scope by a parameter of
/// another name, so it is well typed only if nothing in it relies on being
/// about `x` itself. Three refusals make sure of that, without the
/// variables' types, which the unifier doesn't have. They read `?m`'s
/// recorded type and the order of its scope, which are about the context
/// `?m` was made in, so the reading is taken only while the spine still
/// begins with exactly the variables of that context ([`Meta::scope`]):
/// for a `_` under a lambda since applied to another variable (`(t => …
/// ?m n t …) w`), a level in the recorded type no longer names the
/// variable the spine has, and nothing is solved. `?m`'s recorded type
/// (the type of its arguments and result) mustn't mention a repeated
/// variable: with `?m …: (y: A) → C x y`, `rhs: C x x` would be read as
/// `C a a`. `rhs` mustn't mention a variable that came into scope after the
/// first repeated one and isn't repeated itself, since its type may
/// mention `x` (`h: P x`, used as a `P a`): the levels returned, which the
/// caller takes out of the renaming. And `rhs` mustn't mention an unknown,
/// which is applied to the whole scope and whose solution could then be
/// either. Then `rhs` is typed by the variables before `x` and the
/// repeated ones alone, and renaming those to the parameters keeps its
/// typing.
///
/// `None` (nothing changes: repeated variables are left out of the
/// solution) outside [`unify_reading_arguments`], when there are none, when
/// `?m`'s type or scope isn't recorded or the spine no longer begins with
/// that scope,
/// or when a variable is repeated any other way: twice within the scope,
/// twice among the arguments, or three times.
pub(super) fn arguments_over_scope(
    g: &Unifier<'_>,
    level: usize,
    m: usize,
    variables: &[(usize, usize)],
    repeated: &[usize],
    rhs: &Value,
) -> Result<Option<Vec<usize>>> {
    if repeated.is_empty() || !g.attempt.reading_arguments.get() {
        return Ok(None);
    }
    let Some((ty, scope)) = g.store.meta_type(m) else {
        return Ok(None);
    };
    let in_own_context = g.store.meta_scope(m).is_some_and(|made| {
        made.len() == scope
            && made
                .iter()
                .enumerate()
                .all(|(p, l)| variables.contains(&(p, *l)))
    });
    if !in_own_context {
        return Ok(None);
    }
    let mut first = None;
    for l in repeated {
        let mut at = variables.iter().filter(|(_, v)| v == l).map(|(p, _)| *p);
        let (Some(inner), Some(outer), None) = (at.next(), at.next(), at.next()) else {
            return Ok(None);
        };
        if !(inner < scope && scope <= outer) {
            return Ok(None);
        }
        first = Some(first.map_or(inner, |f: usize| f.min(inner)));
    }
    let Some(first) = first else {
        return Ok(None);
    };
    let Some(ty) = quote_at_most(g, level, &ty, KNOWN_CAP)? else {
        return Ok(None);
    };
    if crate::matching::free_levels(&ty, level)
        .iter()
        .any(|l| repeated.contains(l))
        || mentions_unknown(g, level, rhs)?
    {
        return Ok(None);
    }
    Ok(Some(
        variables
            .iter()
            .filter(|(p, l)| first < *p && *p < scope && !repeated.contains(l))
            .map(|(_, l)| *l)
            .collect(),
    ))
}

/// [`solve`] for `?m spine = rhs` where the spine is distinct variables but
/// for one argument `e`, a stuck computation ([`unify_abstracting`]): the
/// solution is `rhs` with each occurrence of `e` (as written) replaced by
/// the parameter in its place, as Lean's `kabstract` makes a motive.
/// `?j (peekIn modes 0 items)` against `Call left (rest => Done (isSome
/// LParen (peekIn modes 0 items) && piBinderAhead rest))` gives `?j := x =>
/// Call left (rest => Done (isSome LParen x && piBinderAhead rest))`.
///
/// Only where that is the one solution to take: `e` mentions no unknown,
/// and mentions a variable `v` that `?m` can't (`items`, bound inside the
/// other side). So no solution can keep any occurrence of `e`, and
/// replacing all of them is not a choice among several, as it would be for
/// an `e` that `?m` could mention (`?j (f a)` against `g (f a) (f a)` has
/// four solutions). That needs `v` to occur nowhere else in `rhs`: the
/// inner [`solve`]'s renaming refuses a solution that mentions it, so
/// nothing is solved then
/// (`examples/reject/continuation-abstracting-variable-outside.sw`). An
/// `rhs` with an unknown in it is refused too, since renaming would prune
/// that unknown's dependence on `v` (`?m e = F (?n v)` gives `?n := _ =>
/// …`, one solution of several: `?n` may use `v` through `e`). Nothing is
/// solved if `e` doesn't occur. If that finds nothing, the same is tried
/// with both sides' accessor calls written as projections
/// ([`accessors_as_projections`]), so a needle and a goal that spell a field
/// differently meet; the solution is then spelled with projections, and the
/// refusals above apply to the rewritten goal, which is convertible to the
/// original, so a variable or unknown found only in an argument the rewrite
/// drops doesn't count. Unlike [`solve`], the spine's other
/// arguments must be distinct variables: `()` and ignorable positions
/// aren't handled. The solution is checked by comparing `?m spine` with
/// `rhs` again.
pub(super) fn solve_abstracting(
    g: &Unifier<'_>,
    level: usize,
    m: usize,
    spine: &[Elim],
    rhs: &Value,
) -> Result<bool> {
    let _once = ScopedCell::set(&g.attempt.abstracting, false);
    let mut seen = HashSet::default();
    let mut needle = None;
    for (at, elim) in spine.iter().enumerate() {
        let Elim::App(arg, icit) = elim else {
            return Ok(false);
        };
        match force_solved(g, arg.clone())? {
            Value::Neutral(Head::Var(l, _, _), s) if s.is_empty() => {
                if !seen.insert(l) {
                    return Ok(false);
                }
            }
            e @ (Value::Neutral(Head::Var(..) | Head::Def(_), _) | Value::Call(..))
                if needle.is_none() =>
            {
                if !matches!(
                    force(g, e.clone())?,
                    Value::Neutral(Head::Var(..) | Head::Def(_), _)
                ) {
                    return Ok(false);
                }
                needle = Some((at, *icit, e));
            }
            _ => return Ok(false),
        }
    }
    let Some((at, icit, e)) = needle else {
        return Ok(false);
    };
    // As written first, so a goal that matches keeps its solution as it is;
    // with accessors as projections only where that found nothing.
    for normalise in [false, true] {
        if abstract_once(g, level, m, spine, rhs, (at, icit, &e), &seen, normalise)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// One attempt of [`solve_abstracting`], for the spine's stuck argument
/// `(at, icit, e)` and its variables `seen`; `normalise` writes accessor
/// calls as projections on both sides first.
#[allow(clippy::too_many_arguments)]
pub(super) fn abstract_once(
    g: &Unifier<'_>,
    level: usize,
    m: usize,
    spine: &[Elim],
    rhs: &Value,
    (at, icit, e): (usize, Icit, &Value),
    seen: &HashSet<usize>,
    normalise: bool,
) -> Result<bool> {
    let written = |t: Term| {
        if normalise {
            accessors_as_projections(g, &t)
        } else {
            Ok(t)
        }
    };
    let needle = written(quote_as_written(g, level, e)?)?;
    if needle.subterms().any(|(t, _)| matches!(t, Term::Meta(_)))
        || crate::matching::free_levels(&needle, level)
            .iter()
            .all(|l| seen.contains(l))
    {
        return Ok(false);
    }
    let hay = written(quote_as_written(g, level, rhs)?)?;
    if hay.subterms().any(|(t, _)| matches!(t, Term::Meta(_)))
        || !hay
            .subterms()
            .any(|(t, under)| crate::matching::same_shifted(&needle, t, under, 0))
    {
        return Ok(false);
    }
    let Ok(abstracted) = crate::check::abstract_needle(g, &hay, level, &needle, 1, &Term::Var(0))
    else {
        return Ok(false);
    };
    let env: Vec<Value> = (0..=level).map(Value::var_unmarked).collect();
    let body = eval(g, &env, &abstracted)?;
    let mut opened = spine.to_vec();
    opened[at] = Elim::App(Value::var_unmarked(level), icit);
    let trail = g.store.meta_trail.borrow().len();
    if solve(g, level + 1, m, &opened, &body)?
        && unify(
            g,
            level,
            &Value::Neutral(Head::Meta(m), spine.iter().cloned().collect()),
            rhs,
        )?
    {
        return Ok(true);
    }
    undo_since(g, trail);
    Ok(false)
}

/// `term` with each saturated call of a field-accessor-shaped definition
/// (`Mark.left {t} v`: a function whose body is a `case` on its last
/// parameter, with one branch returning a field) written as the primitive
/// projection it computes to (`v.2`), so that [`solve_abstracting`] finds a
/// needle written one way in a goal that holds the other: a goal stated with
/// accessors, after `Parse.runFrom` has run, reads the state's fields as
/// projections. The test is structural, so a hand-written definition of that
/// shape counts too. Only record types with eta, as the kernel only takes a
/// projection of those; the arguments before the record are dropped because
/// the body can't name them, whatever they are. Opaque definitions and ones
/// with a native are left alone: they aren't convertible to the projection.
pub(super) fn accessors_as_projections(g: &Ev, term: &Term) -> Result<Term> {
    term.rewrite_up(g, &mut |t| {
        let (Term::Def(d), args) = t.spine() else {
            return Ok(None);
        };
        let Some((data, field)) = accessor_field(g, *d, args.len()) else {
            return Ok(None);
        };
        let record = (*args[args.len() - 1]).clone();
        Ok(Some(Term::Proj(data, field, Rc::new(record))))
    })
}

/// The record type and field that definition `d`, called with `args`
/// arguments, takes out of its last argument, if it is field-accessor
/// shaped (see [`accessors_as_projections`]).
pub(crate) fn accessor_field(
    g: &Ev,
    d: DefId,
    args: usize,
) -> Option<(stitchwort_core::DataId, usize)> {
    // An opaque definition never unfolds, nor does a proof (rule F), and
    // one with a native isn't taken apart by record eta: none is
    // convertible to the projection.
    if g.def(d).opaque() || g.def(d).proof() || stitchwort_core::value::eta_held(g, d) {
        return None;
    }
    let body = g.def(d).computing_body()?;
    if body.count_lams() != args || args == 0 {
        return None;
    }
    let Term::Case(0, data, branches) = body.peel_lams(args).strip_loc() else {
        return None;
    };
    let [branch] = &**branches else {
        return None;
    };
    let Some(Term::Var(field)) = branch.body.as_ref().map(|b| b.strip_loc()) else {
        return None;
    };
    if !g.data(*data).eta() || *field >= branch.names.len() {
        return None;
    }
    Some((*data, branch.names.len() - 1 - field))
}

/// [`unify_solving_arguments`], except that an unknown applied to variables
/// and one stuck computation `e`, as `?j e`, is solved by abstracting `e`
/// from the other side ([`solve_abstracting`]). For a caller whose other
/// comparisons have all failed: `Parse.followsThen`'s continuation `?j`,
/// once its first parser `?p` is known, meets `?j (?p ())` inside the
/// goal's parser, `?p ()` unfolded to a computation stuck on what the
/// parser read, where no pattern can solve it.
pub(crate) fn unify_abstracting(
    g: &Unifier<'_>,
    level: usize,
    a: &Value,
    b: &Value,
    at: &'static std::panic::Location<'static>,
) -> Result<bool> {
    let _abstracting = ScopedCell::set(&g.attempt.abstracting, true);
    let _solving = ScopedCell::set(&g.attempt.solving_arguments, true);
    let _memo = Scoped::set(&g.attempt.call_memo, None);
    unify_at(g, level, a, b, at)
}

/// [`unify_solving_arguments`], except that an unknown applied to a
/// variable of its own scope again, as `?f … key … key other`, is solved by
/// reading the other side's `key` as the argument
/// ([`arguments_over_scope`]). For a caller whose other comparisons have
/// all failed, so that nothing they accept is solved another way: the
/// reading is one solution of several.
///
/// It succeeds only if that reading solved an unknown. Otherwise its
/// success would come from comparing by arguments without the call memo
/// alone, which the caller's comparison failing doesn't ask for: a
/// comparison of a `_` function's call with another unknown (`Parse.runsBind
/// num _ …`'s `j v` against `Parse.runsPure _ after`'s value), failing until
/// a later argument or a retried body says what the function is, would be
/// solved now with the function's result not depending on its argument
/// (SW-5861).
pub(crate) fn unify_reading_arguments(
    g: &Unifier<'_>,
    level: usize,
    a: &Value,
    b: &Value,
    at: &'static std::panic::Location<'static>,
) -> Result<bool> {
    let _reading = ScopedCell::set(&g.attempt.reading_arguments, true);
    let _read = ScopedCell::set(&g.attempt.read_an_argument, false);
    let _solving = ScopedCell::set(&g.attempt.solving_arguments, true);
    let _memo = Scoped::set(&g.attempt.call_memo, None);
    Ok(unify_at(g, level, a, b, at)? && g.attempt.read_an_argument.get())
}

/// Whether data type `d` has exactly one value: one constructor, without
/// fields or indices (`()`).
pub(super) fn has_one_value(g: &Ev, d: stitchwort_core::DataId) -> bool {
    let data = g.data(d);
    data.indices().is_empty() && data.ctors().len() == 1 && data.ctors()[0].fields.is_empty()
}

pub(super) type Renamed<T> = std::result::Result<T, Fail>;

/// Quotes `value` (in a context of `cod` variables) into a term in a context of
/// `dom` variables, following `renaming`. Fails if `value` mentions `m` itself
/// (no circular solutions) or a variable the renaming doesn't cover.
///
/// A glued call is written as the call (docs/proposals/folded-calls.md,
/// stage 3), so a solution says `invalid r`, not what that computes to. If
/// its arguments can't be written (they mention `m` or a variable out of
/// scope, which its unfolding may not), its unfolding is written instead,
/// as without gluing. Inside a call's arguments (`in_call`), nothing is
/// pruned: the call may not need the argument, so pruning there would
/// solve a metavariable the unfolded solution leaves alone; stage 3
/// changes how solutions are written, not what is solved (as decided after
/// stage 2 for matching calls by their arguments). Such an argument fails
/// instead, and the unfolding is written.
///
/// A call that steps at once ([`matches_at_once`]) is written as its
/// unfolding, except a membership `x ∈ xs` that is the whole value:
/// `byDecision: 5 ∈ [1, …]` solves its `p` with that, and `auto` decides a
/// membership it can see at far less cost than the chain of equations it
/// unfolds to (`auto.rs`, `decide_listed_membership`; SW-7539).
///
/// The term written is a tree, while the value may share its parts (`grow n
/// (Node t t)`), so it can be exponentially larger: like [`quote`], it may
/// have at most the budget's size limit of nodes, or fails with
/// [`ResourceError::Size`] (SW-2409).
///
/// Unfolding a call that steps at once computes, and neither the steps nor
/// the nodes bound the size of the numbers: `Nat.bitLengthSquaring 64 n 1 2
/// []` squares its power at each of 64 levels under a test on the unknown
/// `n`, heading for 2^(2^64) in a few hundred steps (SW-7631). So past
/// [`CHEAP_WORDS`] words of big-number work the value is written with its
/// calls as calls, as where it is too large. That may need the work too (an
/// argument that can't be written has its call unfolded), and then the value
/// is written as it would be with no bound: one here never refuses a solution.
///
/// Nor is a literal's recursion written out: `pages 1000`, or `Effect.bind
/// (pages 1000) k`, steps at once, and so does what it steps to, a thousand
/// times. So a value that takes more than [`UNROLLED_STEPS`] steps to write
/// is written with its calls as calls too, by the same rule (SW-8757).
pub(super) fn rename(
    g: &Unifier<'_>,
    m: usize,
    renaming: &HashMap<usize, usize>,
    dom: usize,
    cod: usize,
    value: &Value,
    in_call: bool,
) -> Renamed<Term> {
    let root_def = match value {
        Value::Neutral(Head::Def(id), _) | Value::Call(id, ..) => Some(id.0),
        _ => None,
    };
    let read = |at_once_as_written: bool| {
        let size = Sized {
            nodes: std::cell::Cell::new(0),
            limit: g.machine.budget.size_limit(),
            root_def,
            at_once_as_written,
            unwritten: std::cell::RefCell::default(),
        };
        let renamed = rename_in(g, &size, m, renaming, dom, cod, value, in_call);
        g.machine.budget.note_readback(size.nodes.get());
        renamed
    };
    let budget = &g.machine.budget;
    let ran_out_in = budget.take_ran_out_in();
    budget.set_ran_out_in(ran_out_in);
    let as_written = g.attempt.calls_as_written.get();
    let trail = g.store.meta_trail.borrow().len();
    let cheap = |at_once_as_written: bool| {
        let read = budget
            .limited_words(CHEAP_WORDS, || {
                let mut steps = if as_written { u64::MAX } else { UNROLLED_STEPS };
                budget.limited(&mut steps, || read(at_once_as_written))
            })
            .map(Option::flatten);
        if matches!(read, Ok(None)) {
            undo_since(g, trail);
        }
        read
    };
    let first = match cheap(as_written) {
        Ok(None) => {
            let noted = budget.take_too_large();
            let calls = if as_written { Ok(None) } else { cheap(true) };
            match calls {
                // No solution, or the operation itself ran out.
                Err(e) if !matches!(e, Fail::Out(ResourceError::Size(_))) => Err(e),
                Err(e) if budget.exhausted().is_some() => Err(e),
                calls => {
                    budget.set_ran_out_in(ran_out_in);
                    if let Ok(Some(term)) = calls {
                        // As after a read too large to write, below: a later
                        // error for a value too large to write, which comes
                        // of computing this one again, says what it was.
                        budget.set_too_large(noted.or(root_def));
                        Ok(term)
                    } else {
                        budget.set_too_large(noted);
                        read(as_written)
                    }
                }
            }
        }
        Ok(Some(term)) => Ok(term),
        Err(e) => Err(e),
    };
    match first {
        // A hypothesis's call that steps at once and computes to a huge
        // value (`q (grow 22 (Leaf x))`) would make the solution too large
        // to write: written as the call it is convertible, and small
        // (SW-4237).
        Err(Fail::Out(e @ ResourceError::Size(_))) if budget.exhausted().is_none() => {
            let noted = budget.take_too_large();
            let noted_in = budget.take_ran_out_in();
            match read(true) {
                Err(Fail::Out(ResourceError::Size(_))) if budget.exhausted().is_none() => {
                    budget.set_too_large(noted);
                    budget.set_ran_out_in(noted_in);
                    Err(Fail::Out(e))
                }
                Ok(term) => {
                    budget.set_too_large(noted);
                    budget.set_ran_out_in(ran_out_in);
                    Ok(term)
                }
                other => other,
            }
        }
        other => other,
    }
}

/// The steps [`rename`] gives to writing a solution with the calls that step
/// at once unfolded, and then to writing it with them as calls: as many as
/// an ordinary read-back is given first
/// ([`stitchwort_core::budget::FIRST_READ_STEPS`]).
const UNROLLED_STEPS: u64 = stitchwort_core::budget::FIRST_READ_STEPS;

/// How many nodes [`rename`] has written, of how many it may.
pub(super) struct Sized {
    nodes: std::cell::Cell<u64>,
    limit: u64,
    /// The definition whose call the whole value was, for the report.
    root_def: Option<usize>,
    /// Write a call that steps at once as the call too, as [`rename`]'s
    /// second try does when the first was too large.
    at_once_as_written: bool,
    /// The calls that, as arguments of others, can't be written.
    unwritten: std::cell::RefCell<Vec<Unwritten>>,
}

/// A call that can't be written as an argument of another ([`rename_call`]),
/// neither as it is nor unfolded. The unfolding of the call it is given to
/// usually has it again, and that one's of the call around it: in `f (f (f x))`
/// with `x` out of scope, each level would try all below it twice (SW-9341).
struct Unwritten {
    id: stitchwort_core::DefId,
    spine: Spine,
    /// How many solutions there were and the `meta_epoch`: one made or taken
    /// back since may have made it writable.
    solutions: (usize, u64),
}

impl Sized {
    /// Whether the call of `id` to `spine`, an argument, is known not to be
    /// writable. Under more binders than it was found under it isn't either:
    /// a variable of theirs isn't in a value made outside them.
    #[inline(never)]
    fn is_unwritten(&self, g: &Unifier<'_>, id: stitchwort_core::DefId, spine: &Spine) -> bool {
        let unwritten = self.unwritten.borrow();
        !unwritten.is_empty() && {
            let now = solutions(g);
            (unwritten.iter().rev())
                .any(|call| call.id == id && call.solutions == now && call.spine.ptr_eq(spine))
        }
    }

    /// Notes that `arg`, an argument of a call, can't be written.
    #[inline(never)]
    fn note_unwritten(&self, g: &Unifier<'_>, arg: &Value) {
        if let Value::Call(id, spine, _) = arg {
            self.unwritten.borrow_mut().push(Unwritten {
                id: *id,
                spine: spine.clone(),
                solutions: solutions(g),
            });
        }
    }
}

/// [`Unwritten::solutions`] now.
fn solutions(g: &Unifier<'_>) -> (usize, u64) {
    (g.store.meta_trail.borrow().len(), g.store.meta_epoch.get())
}

// `rename_in` recurses once per level of the value, and a value can be
// hundreds of levels deep (a list of 100 numbers computed out, in a goal a
// `match` is generalised over), so its own frame is kept small: it handles
// the forms a deep value is made of (calls, data, constructors and
// applied variables and definitions) and leaves the rest to
// `rename_other`, never inlined. In the playground the whole check must fit
// a stack of 320 KiB (`crates/web/build.rs`).
#[allow(clippy::too_many_arguments)]
pub(super) fn rename_in(
    g: &Unifier<'_>,
    size: &Sized,
    m: usize,
    renaming: &HashMap<usize, usize>,
    dom: usize,
    cod: usize,
    value: &Value,
    in_call: bool,
) -> Renamed<Term> {
    g.machine.budget.step()?;
    let nodes = size.nodes.get() + 1;
    size.nodes.set(nodes);
    if nodes > size.limit {
        return Err(too_large(g, size));
    }
    let go = |v: &Value| rename_in(g, size, m, renaming, dom, cod, v, in_call);
    let value = match force_solved(g, value.clone())? {
        Value::Call(id, spine, unfolding)
            if size.at_once_as_written
                || (nodes == 1 && g.env.registry().is_def(Builtin::ListMem, id))
                || !matches_at_once(g, id, &spine)? =>
        {
            if in_call && size.is_unwritten(g, id, &spine) {
                return Err(Fail::No);
            }
            match rename_call(g, size, m, renaming, dom, cod, id, &spine)? {
                Some(term) => return Ok(term),
                None => force(g, Value::Call(id, spine, unfolding))?,
            }
        }
        other => force(g, other)?,
    };
    let all = |args: &[Value]| -> Renamed<Vec<Rc<Term>>> {
        let mut out = Vec::with_capacity(args.len());
        for a in args {
            out.push(Rc::new(go(a)?));
        }
        Ok(out)
    };
    Ok(match value {
        Value::Data(d, args) => Term::Data(d, all(&args)?),
        Value::Ctor(d, c, args) => Term::Ctor(d, c, all(&args)?),
        Value::Neutral(Head::Def(id), spine) => rename_spine(&go, Term::Def(id), &spine)?,
        Value::Neutral(Head::Var(l, _, _), spine) => {
            let new = *renaming.get(&l).ok_or(Fail::No)?;
            rename_spine(&go, Term::Var(dom - 1 - new), &spine)?
        }
        other => rename_other(g, size, m, renaming, dom, cod, other, in_call)?,
    })
}

/// The error for a value [`rename`] would write more than `size`'s limit of
/// nodes for.
#[cold]
#[inline(never)]
pub(super) fn too_large(g: &Unifier<'_>, size: &Sized) -> Fail {
    g.machine.budget.set_too_large(size.root_def);
    g.machine.budget.note_ran_out();
    Fail::Out(ResourceError::Size(size.limit))
}

/// The call of `id` to `spine` as written, for [`rename_in`]: `None` if an
/// argument can't be ([`Fail::No`]), so that its unfolding is written instead.
#[allow(clippy::too_many_arguments)]
pub(super) fn rename_call(
    g: &Unifier<'_>,
    size: &Sized,
    m: usize,
    renaming: &HashMap<usize, usize>,
    dom: usize,
    cod: usize,
    id: stitchwort_core::DefId,
    spine: &[Elim],
) -> Renamed<Option<Term>> {
    let mut term = Term::Def(id);
    for elim in spine {
        let (arg, icit) = match elim {
            Elim::App(arg, icit) => (arg, *icit),
            // A field of a call ([`stitchwort_core::value::project_call`]).
            Elim::Proj(d, i) => {
                term = Term::Proj(*d, *i, Rc::new(term));
                continue;
            }
            Elim::J { .. } => unreachable!("a call's spine has no `J`"),
        };
        match rename_in(g, size, m, renaming, dom, cod, arg, true) {
            Ok(arg) => term = Term::app_icit(term, arg, icit),
            Err(Fail::Out(e)) => return Err(Fail::Out(e)),
            Err(Fail::No) => {
                size.note_unwritten(g, arg);
                return Ok(None);
            }
        }
    }
    Ok(Some(term))
}

/// [`rename_in`] of a forced value of the forms it doesn't write itself.
#[allow(clippy::too_many_arguments)]
#[inline(never)]
pub(super) fn rename_other(
    g: &Unifier<'_>,
    size: &Sized,
    m: usize,
    renaming: &HashMap<usize, usize>,
    dom: usize,
    cod: usize,
    value: Value,
    in_call: bool,
) -> Renamed<Term> {
    let go = |v: &Value| rename_in(g, size, m, renaming, dom, cod, v, in_call);
    let under = |closure: &Closure| rename_under(g, size, m, renaming, dom, cod, closure, in_call);
    Ok(match value {
        Value::Sort(s) => Term::Sort(s),
        Value::Refl => Term::Refl,
        Value::Pi(x, i, a, b, _) => Term::Pi(
            x,
            i,
            Rc::new(go(&a)?),
            Rc::new(under(&b)?),
            ProofMark::Unknown,
        ),
        Value::Lam(x, i, b, _) => Term::Lam(x, i, Rc::new(under(&b)?), ProofMark::Unknown),
        Value::Nat(n) => Term::Nat(n),
        // Closed: nothing to rename, and no metavariable to occur.
        Value::Chars(c) => quote_internal(g, cod, &Value::Chars(c))?,
        Value::NatAdd(k, base) => native::nat_add_term(g, &k, go(&base)?),
        Value::Eq(t, a, b) => Term::Eq(Some(Rc::new(go(&t)?)), Rc::new(go(&a)?), Rc::new(go(&b)?)),
        Value::Neutral(Head::Meta(m2), spine) if m2 != m => {
            rename_meta(g, size, m, renaming, dom, cod, (m2, &spine), in_call)?
        }
        Value::Neutral(Head::Meta(_), _) => return Err(Fail::No),
        Value::Neutral(Head::Quot(form, _), spine) => {
            rename_quot(g, size, m, renaming, dom, cod, (form, &spine), in_call)?
        }
        Value::Data(..) | Value::Ctor(..) | Value::Neutral(..) => {
            unreachable!("written by `rename_in`")
        }
        // Handled above: the call, or else `force` gave its unfolding.
        Value::Call(..) => unreachable!("a forced value is never a call"),
        Value::Resumption(_) => unreachable!("a handler's resumption never reaches the checker"),
    })
}

/// [`rename_other`] of the body of a binder: its variable, `cod`, is
/// written as `dom`. Out of line, like the other arms with bodies of their
/// own, so that `rename_other`'s frame, on every level of a value under
/// binders, holds only what it passes on.
#[allow(clippy::too_many_arguments)]
#[inline(never)]
pub(super) fn rename_under(
    g: &Unifier<'_>,
    size: &Sized,
    m: usize,
    renaming: &HashMap<usize, usize>,
    dom: usize,
    cod: usize,
    closure: &Closure,
    in_call: bool,
) -> Renamed<Term> {
    let mut renaming = renaming.clone();
    renaming.insert(cod, dom);
    let body = closure.apply(g, Value::var_unmarked(cod))?;
    rename_in(g, size, m, &renaming, dom + 1, cod + 1, &body, in_call)
}

/// [`rename_other`] of another unknown `m2` applied to `spine`, pruned of
/// variables the renaming doesn't cover if it can be.
#[allow(clippy::too_many_arguments)]
#[inline(never)]
pub(super) fn rename_meta(
    g: &Unifier<'_>,
    size: &Sized,
    m: usize,
    renaming: &HashMap<usize, usize>,
    dom: usize,
    cod: usize,
    (m2, spine): (usize, &[Elim]),
    in_call: bool,
) -> Renamed<Term> {
    let go = |v: &Value| rename_in(g, size, m, renaming, dom, cod, v, in_call);
    if !in_call && let Some((m3, kept)) = prune(g, m2, spine, renaming)? {
        let mut term = Term::Meta(m3);
        for elim in kept {
            let Elim::App(v, i) = elim else {
                unreachable!("pruned spines only contain applications")
            };
            term = Term::app_icit(term, go(&v)?, i);
        }
        return Ok(term);
    }
    rename_spine(&go, Term::Meta(m2), spine)
}

/// [`rename_other`] of a quotient form applied to `spine`: the form's own
/// arguments, then what applies its result.
#[allow(clippy::too_many_arguments)]
#[inline(never)]
pub(super) fn rename_quot(
    g: &Unifier<'_>,
    size: &Sized,
    m: usize,
    renaming: &HashMap<usize, usize>,
    dom: usize,
    cod: usize,
    (form, spine): (stitchwort_core::QuotForm, &[Elim]),
    in_call: bool,
) -> Renamed<Term> {
    let go = |v: &Value| rename_in(g, size, m, renaming, dom, cod, v, in_call);
    let n = spine
        .iter()
        .take(form.arity())
        .take_while(|e| matches!(e, Elim::App(..)))
        .count();
    let args = spine[..n]
        .iter()
        .map(|e| match e {
            Elim::App(v, _) => go(v).map(Rc::new),
            Elim::J { .. } | Elim::Proj(..) => {
                unreachable!("counted applications")
            }
        })
        .collect::<Renamed<_>>()?;
    rename_spine(
        &go,
        Term::Quot(form, args, false, ProofMark::Unknown),
        &spine[n..],
    )
}

/// `head` applied to `spine`, each part renamed by `go` ([`rename`]).
pub(super) fn rename_spine(
    go: &dyn Fn(&Value) -> Renamed<Term>,
    head: Term,
    spine: &[Elim],
) -> Renamed<Term> {
    let mut term = head;
    for elim in spine {
        term = match elim {
            Elim::App(v, i) => Term::app_icit(term, go(v)?, *i),
            Elim::J {
                motive, base, ends, ..
            } => {
                // A cast keeps its ends on its proof, as the kernel puts
                // them there, so its solution still computes by rule K.
                let proof = match ends {
                    None => term,
                    Some(e) => Term::Ann(
                        Rc::new(term),
                        Rc::new(Term::Eq(
                            Some(Rc::new(go(&e.ty)?)),
                            Rc::new(go(&e.x)?),
                            Rc::new(go(&e.y)?),
                        )),
                    ),
                };
                Term::J(
                    Rc::new(go(motive)?),
                    Rc::new(go(base)?),
                    Rc::new(proof),
                    ProofMark::Unknown,
                )
            }
            Elim::Proj(d, i) => Term::Proj(*d, *i, Rc::new(term)),
        };
    }
    Ok(term)
}

/// `value`, with `level` variables in scope, as a term over only the first
/// `keep` of them, or `None` if it mentions a later one. An unknown applied
/// to a later variable is pruned, so that its solution can't mention it.
pub(crate) fn strengthen(
    g: &Unifier<'_>,
    level: usize,
    keep: usize,
    value: &Value,
) -> Result<Option<Term>> {
    let renaming: HashMap<usize, usize> = (0..keep).map(|l| (l, l)).collect();
    settle(rename(g, usize::MAX, &renaming, keep, level, value, false))
}

/// Prunes variable `level` from `value`'s spine, when `value` is an unknown
/// applied to distinct variables (`?m e g xs k`): `?m` is solved as a new
/// unknown applied to the others, so its solution can't mention `level`.
/// Anything else is left alone.
pub(crate) fn prune_variable(g: &Unifier<'_>, value: &Value, level: usize) -> Result<()> {
    let Value::Neutral(Head::Meta(m), spine) = force(g, value.clone())? else {
        return Ok(());
    };
    let mut renaming = HashMap::default();
    for elim in &spine {
        if let Elim::App(v, _) = elim
            && let Value::Neutral(Head::Var(l, _, _), s) = force(g, v.clone())?
            && s.is_empty()
            && l != level
        {
            renaming.insert(l, l);
        }
    }
    prune(g, m, &spine, &renaming)?;
    Ok(())
}

/// Pruning: `?m2 spine` appears in a solution, but some of its arguments are
/// variables the solution can't mention. If the spine is distinct variables,
/// `?m2` can't depend on those positions in any solution, so solve it as a new
/// metavariable applied to only the remaining arguments. Returns the new
/// metavariable and the arguments it keeps.
pub(super) fn prune(
    g: &Unifier<'_>,
    m2: usize,
    spine: &[Elim],
    renaming: &HashMap<usize, usize>,
) -> Result<Option<(usize, Vec<Elim>)>> {
    if frozen(g, m2) {
        return Ok(None); // pruning would solve it
    }
    let mut levels = Vec::new();
    for elim in spine {
        match elim {
            Elim::App(v, _) => match force(g, v.clone())? {
                Value::Neutral(Head::Var(l, _, _), s) if s.is_empty() && !levels.contains(&l) => {
                    levels.push(l);
                }
                _ => return Ok(None),
            },
            Elim::J { .. } | Elim::Proj(..) => return Ok(None),
        }
    }
    if levels.iter().all(|l| renaming.contains_key(l)) {
        return Ok(None);
    }
    let span = g.store.metas.borrow()[m2].span;
    let m3 = g.store.new_meta(span);
    let n = spine.len();
    // Known for a tuple pattern on a proof of it (`crate::prop_unknown`).
    let proposition = matches!(g.store.meta_type(m2),
        Some((Value::Sort(Sort::Prop), arity)) if arity == n)
        || g.store.pruned_proposition(m2) == Some(n);
    let mut body = Term::Meta(m3);
    let mut kept = Vec::new();
    for (i, (elim, level)) in spine.iter().zip(&levels).enumerate() {
        if renaming.contains_key(level) {
            let Elim::App(_, icit) = elim else {
                unreachable!()
            };
            body = Term::app_icit(body, Term::Var(n - 1 - i), *icit);
            kept.push(elim.clone());
        }
    }
    for elim in spine.iter().rev() {
        let Elim::App(_, icit) = elim else {
            unreachable!()
        };
        body = Term::Lam("x".into(), *icit, Rc::new(body), ProofMark::Unknown);
    }
    if proposition {
        g.store.set_pruned_proposition(m3, kept.len());
    }
    g.store.solve_meta(m2, eval(g, &[], &body)?);
    Ok(Some((m3, kept)))
}
