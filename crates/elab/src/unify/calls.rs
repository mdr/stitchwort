//! Comparing two calls of one definition: the memo of pairs found different,
//! staleness and blocking of values, and the "alike" tests that let a
//! comparison skip unfolding.

use super::*;

/// The pairs of calls of one definition found different during one
/// outermost comparison, filed by [`CallKey`] and found again by their
/// shapes (`ShapeMemo`); see the note above. Also the stuck sums found to
/// have nothing for rule E to read ([`reread_sum`]).
#[derive(Default)]
pub(crate) struct CallMemo {
    calls: ShapeMemo<CallKey>,
    /// The pairs that failed only at the end of their run, when a part put
    /// aside ([`Task::Later`]) differed for good, and beside each, in
    /// `aside` at the same place, the parts it had put aside ("Pairs that
    /// failed late" in `run.rs`).
    late: ShapeMemo<CallKey>,
    aside: HashMap<ShapeKey<CallKey>, Vec<Rc<[Aside]>>>,
    sums: ((Effects, bool), nat_add::Unread),
    /// The pairs found equal with nothing solved ("Pairs found equal" in
    /// `run.rs`).
    equal: ShapeMemo<CallKey>,
    /// The pairs that failed as the last of their run ("The last pair of a
    /// run" in `run.rs`), and how many are filed where, so that nothing is
    /// hashed where there are none.
    last: ShapeMemo<LastKey>,
    last_at: HashMap<LastKey, usize>,
    /// The first calls met whose arguments differ in a large number.
    apart: Option<NumbersApart>,
}

/// Two calls of one definition with a number for the same argument that
/// isn't the same in both, `s.drop (n + 1000)` and `s.drop (n + 1001)`: for
/// the message of a comparison that ran out unfolding them. Nothing that is
/// decided depends on it.
#[derive(Clone)]
pub(crate) struct NumbersApart {
    pub(crate) definition: DefId,
    pub(crate) numbers: [Rc<BigUint>; 2],
    /// Whether they are added to something, the same in both, `n + 1000`.
    pub(crate) added: bool,
}

/// What a [`LastPair`] is filed under besides its shapes: level, what had
/// been solved and put aside, and the rules in force.
type LastKey = (usize, Effects, Rules);

/// The fewest evaluation steps a failed comparison takes to be recorded as a
/// [`LastPair`]: more than filing it does. In this crate's tests, whose pairs
/// are small, every one is.
const WORTH_FILING: u64 = if cfg!(test) { 0 } else { 20_000 };

/// How long a work list is looked through for other pairs ([`last_pair`]).
const LAST_LOOK: usize = 64;

/// Keeps what the outermost comparison noted of numbers that differ, now
/// that it has run out, for the declaration's error
/// ([`crate::state::Attempt::numbers_apart`]).
#[cold]
#[inline(never)]
pub(super) fn keep_numbers_apart(g: &Unifier<'_>) {
    let memo = g.attempt.call_memo.borrow();
    if let Some(apart) = memo.as_ref().and_then(|memo| memo.apart.clone()) {
        *g.attempt.numbers_apart.borrow_mut() = Some(apart);
    }
}

#[cfg(test)]
impl CallMemo {
    /// How many pairs are recorded as failing as the last of their run.
    pub(super) fn last_recorded(&self) -> usize {
        self.last_at.values().sum()
    }
}

/// A pair that was all its run had left to compare when it was met: if the
/// run fails, comparing the pair alone from there does ("The last pair of a
/// run" in `run.rs`).
pub(super) struct LastPair {
    key: LastKey,
    a: Value,
    b: Value,
    /// The steps taken when it was met.
    steps: u64,
}

/// What [`last_pair`] found.
pub(super) enum Last {
    /// Known to fail from here.
    Fails,
    /// To be recorded if the run fails.
    Watched(LastPair),
    /// Other pairs are left too, or the record doesn't apply here.
    Not,
}

/// `a` against `b`, just taken off a list with `work` left on it, in a run
/// whose failure is `undone` by its caller or not.
#[inline(never)]
pub(super) fn last_pair(
    g: &Unifier<'_>,
    level: usize,
    (a, b): (&Value, &Value),
    work: &[Task],
    undone: bool,
) -> Result<Last> {
    if !g.attempt.solving_arguments.get()
        || g.attempt.waiting.borrow().is_some()
        || !g.store.epoch_adds_nothing()
        || work.len() > LAST_LOOK
        || !work
            .iter()
            .all(|task| matches!(task, Task::Open(..) | Task::Fill(..)))
    {
        return Ok(Last::Not);
    }
    let key = (level, effects(g), rules(g));
    if undone && failed_before(g, key, a, b)? {
        return Ok(Last::Fails);
    }
    Ok(Last::Watched(LastPair {
        key,
        a: a.clone(),
        b: b.clone(),
        steps: g.machine.budget.total_work(),
    }))
}

/// Whether `a` against `b` is recorded under `key` ([`last_pair`]).
fn failed_before(g: &Unifier<'_>, key: LastKey, a: &Value, b: &Value) -> Result<bool> {
    let mut memo = g.attempt.call_memo.borrow_mut();
    let Some(memo) = memo.as_mut() else {
        return Ok(false);
    };
    if !memo.last_at.contains_key(&key) {
        return Ok(false);
    }
    let at = memo.last.file(&g.ev, key, a, b)?;
    memo.last.contains(&g.ev, &at, a, b)
}

/// Records the `pairs` that were the last of a run, now that it has failed:
/// those that took a while, and put no row constraint aside and gave no
/// fallback since, neither of which their caller takes back.
#[inline(never)]
// `WORTH_FILING` is 0 in tests.
#[allow(clippy::absurd_extreme_comparisons)]
pub(super) fn record_last(g: &Unifier<'_>, pairs: &[LastPair]) -> Result<()> {
    let (_, postponed, fallbacks) = effects(g);
    let steps = g.machine.budget.total_work();
    let mut memo = g.attempt.call_memo.borrow_mut();
    let Some(memo) = memo.as_mut() else {
        return Ok(());
    };
    for LastPair {
        key,
        a,
        b,
        steps: from,
    } in pairs
    {
        if steps - from < WORTH_FILING || (postponed, fallbacks) != (key.1.1, key.1.2) {
            continue;
        }
        let at = memo.last.file(&g.ev, *key, a, b)?;
        memo.last.insert(at, a, b);
        *memo.last_at.entry(*key).or_default() += 1;
    }
    Ok(())
}

/// A pair put aside ([`Task::Later`]): its level and two sides.
pub(super) type Aside = (usize, Value, Value);

/// A pair of calls whose comparison is open ([`Task::Open`]).
pub(super) type OpenCalls = (ShapeKey<CallKey>, Value, Value);

/// What a pair of calls in a [`CallMemo`] is filed under besides its
/// shapes: level, the definition called, what had been solved and put aside
/// when it was compared ([`Effects`]), the rules in force ([`Rules`]), and
/// whether every unfolding kept was made with the solutions there are
/// ([`MetaStore::epoch_adds_nothing`](crate::state::MetaStore::epoch_adds_nothing);
/// "Unfoldings kept from before" in `run.rs`).
pub(super) type CallKey = (usize, DefId, Effects, Rules, bool);

/// The rules in force that differ from place to place within one outermost
/// comparison. A pair that fails by the narrower may be equal by the others,
/// so an answer is only for a pair met under the same ones.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) struct Rules {
    /// Inside a comparison of arguments, where [`same_field_calls`] is off.
    in_arguments: bool,
    /// Where record eta is off (`NO_ETA`).
    without_eta: bool,
    /// Whether a stuck computation may be abstracted (`Attempt::abstracting`),
    /// which is off while such a solution is checked.
    abstracting: bool,
}

fn rules(g: &Unifier<'_>) -> Rules {
    Rules {
        in_arguments: g.attempt.argument_checks.get() > 0,
        without_eta: without_eta(),
        abstracting: g.attempt.abstracting.get(),
    }
}

/// What a comparison has done so far, as far as a later one can tell: what
/// is solved ([`MetaStore::solved_state`](crate::state::MetaStore::solved_state)),
/// how many row constraints [`unify_postponing`] has put aside, and how many
/// fallbacks have been given ([`fill_arguments`]), since a pair answered at
/// once gives none.
pub(super) type Effects = ((u64, u64), usize, u64);

pub(super) fn effects(g: &Unifier<'_>) -> Effects {
    (
        g.store.solved_state(),
        g.attempt.postponed.borrow().as_ref().map_or(0, Vec::len),
        g.store.fallbacks_given.get(),
    )
}

/// `value` read by rule E (`nat_add::reread`), the sums found to have
/// nothing to read kept in the outermost comparison's [`CallMemo`] while
/// nothing is solved, taken back or put aside: a solution can give such a
/// sum's bottom something to unfold, and so can an unfolding made anew, as
/// for [`CallKey`].
pub(super) fn reread_sum(g: &Unifier<'_>, value: &Value) -> Result<Option<Value>> {
    let now = (effects(g), g.store.epoch_adds_nothing());
    // Taken out of the memo while the walk evaluates, and put back after.
    let mut unread = match g.attempt.call_memo.borrow_mut().as_mut() {
        Some(memo) if memo.sums.0 == now => std::mem::take(&mut memo.sums.1),
        _ => nat_add::Unread::default(),
    };
    let read = nat_add::reread(g, value, force, |x| unfold_folded(g, x), &mut unread)?;
    if let Some(memo) = g.attempt.call_memo.borrow_mut().as_mut()
        && effects(g) == now.0
    {
        memo.sums = (now, unread);
    }
    Ok(read)
}

/// Where `a` against `b` is filed in the [`CallMemo`] now, if they are
/// calls of one definition and the record applies: while solving from
/// arguments, and no pair may wait.
pub(super) fn call_key(
    g: &Unifier<'_>,
    level: usize,
    a: &Value,
    b: &Value,
) -> Result<Option<ShapeKey<CallKey>>> {
    let (Value::Call(i1, _, _), Value::Call(i2, _, _)) = (a, b) else {
        return Ok(None);
    };
    if i1 != i2 || !g.attempt.solving_arguments.get() || g.attempt.waiting.borrow().is_some() {
        return Ok(None);
    }
    let mut memo = g.attempt.call_memo.borrow_mut();
    let Some(memo) = memo.as_mut() else {
        return Ok(None);
    };
    let new = g.store.epoch_adds_nothing();
    memo.calls
        .file(&g.ev, (level, *i1, effects(g), rules(g), new), a, b)
        .map(Some)
}

/// Whether `a` against `b`, filed at `at`, was found different
/// ([`CallMemo`]).
pub(super) fn known_different(
    g: &Unifier<'_>,
    at: &ShapeKey<CallKey>,
    a: &Value,
    b: &Value,
) -> Result<bool> {
    match g.attempt.call_memo.borrow().as_ref() {
        Some(memo) => memo.calls.contains(&g.ev, at, a, b),
        None => Ok(false),
    }
}

/// Whether `a` against `b`, filed at `at`, are alike or were found equal
/// ([`CallMemo`]'s `equal`).
pub(super) fn known_equal(
    g: &Unifier<'_>,
    at: &ShapeKey<CallKey>,
    a: &Value,
    b: &Value,
) -> Result<bool> {
    if at.1 == at.2 && stitchwort_core::value::same_value(a, b) {
        return Ok(true);
    }
    match g.attempt.call_memo.borrow().as_ref() {
        Some(memo) => memo.equal.contains(&g.ev, at, a, b),
        None => Ok(false),
    }
}

/// Records `a` against `b`, filed at `at` when their comparison began, as
/// equal, now that it has ended without failing and `work` is what is left:
/// if it solved nothing and put no part aside.
pub(super) fn record_equal(
    g: &Unifier<'_>,
    at: ShapeKey<CallKey>,
    (a, b): (&Value, &Value),
    work: &[Task],
) {
    let waits = |task: &Task| match task {
        Task::Later(.., under) => under.iter().any(|(other, _, _)| *other == at),
        _ => false,
    };
    if at.0.2 != effects(g) || work.iter().any(waits) {
        return;
    }
    if let Some(memo) = g.attempt.call_memo.borrow_mut().as_mut() {
        memo.equal.insert(at, a, b);
    }
}

/// The parts `a` against `b`, filed at `at`, had put aside when it failed
/// late, if it did ([`CallMemo`]'s `late`).
pub(super) fn known_late(
    g: &Unifier<'_>,
    at: &ShapeKey<CallKey>,
    a: &Value,
    b: &Value,
) -> Result<Option<Rc<[Aside]>>> {
    let memo = g.attempt.call_memo.borrow();
    let Some(memo) = memo.as_ref() else {
        return Ok(None);
    };
    Ok(match memo.late.position(&g.ev, at, a, b)? {
        Some(i) => memo.aside.get(at).and_then(|filed| filed.get(i)).cloned(),
        None => None,
    })
}

/// The pairs of calls whose comparison is open on `work`, outermost first.
pub(super) fn open_on(work: &[Task]) -> Rc<[OpenCalls]> {
    work.iter()
        .filter_map(|task| match task {
            Task::Open(at, a, b) => Some((*at, a.clone(), b.clone())),
            _ => None,
        })
        .collect()
}

/// Records as failing late the pairs in `open`, those whose comparison
/// was open when `first` was put aside, now that `first` differs for
/// good and the run with it: those that solved nothing, each with the
/// parts put aside while it was open, in the order they were put aside
/// (`first`, the oldest still waiting, then those still on `work`, whose
/// bottom is the newest). `open` is a stack, so a pair at the same place
/// in a later part's list is the same comparison still open.
pub(super) fn record_late(g: &Unifier<'_>, first: Aside, open: &[OpenCalls], work: &[Task]) {
    let now = effects(g);
    let mut memo = g.attempt.call_memo.borrow_mut();
    let Some(memo) = memo.as_mut() else {
        return;
    };
    for (i, (at, a, b)) in open.iter().enumerate() {
        if at.0.2 != now {
            continue;
        }
        let mut aside = vec![first.clone()];
        for task in work.iter().rev() {
            if let Task::Later(level, x, y, _, under) = task
                && under.get(i).is_some_and(|(other, _, _)| other == at)
            {
                aside.push((*level, x.clone(), y.clone()));
            }
        }
        memo.late.insert(*at, a, b);
        memo.aside.entry(*at).or_default().push(aside.into());
    }
}

/// Records as different the pairs whose comparison was open when the
/// comparison `work` is the rest of failed, those that solved nothing.
pub(super) fn record_different(g: &Unifier<'_>, work: &[Task]) {
    let now = effects(g);
    let mut memo = g.attempt.call_memo.borrow_mut();
    let Some(memo) = memo.as_mut() else {
        return;
    };
    for task in work {
        if let Task::Open(at, a, b) = task
            && at.0.2 == now
        {
            memo.calls.insert(*at, a, b);
        }
    }
}

/// Whether `v` may be a definition stuck on an unknown, as far as can be
/// told cheaply: a call of one with an argument that is an unknown not
/// solved yet (or `k + ` one), or such a call itself, [`BLOCKED_DEPTH`]
/// calls deep at most; or a field of an unknown not solved yet, `?r.f`,
/// which is what such a call of an accessor is under record eta.
pub(super) fn blocked(g: &Unifier<'_>, v: &Value) -> Result<bool> {
    blocked_within(g, v, BLOCKED_DEPTH)
}

/// How deep [`blocked`] looks.
pub(super) const BLOCKED_DEPTH: usize = 3;

/// Whether `v` is a call whose own `match` waits for an unknown not solved
/// yet, up to [`WAITS_DEPTH`] calls down: `first (keep (f (g ?x))) rest` is
/// stuck on `keep …`, that on `f …`, and so on. [`blocked`] looks at every
/// argument, so it stops after [`BLOCKED_DEPTH`] calls; this follows only the
/// argument each call is stuck on, which has been computed already. Such a
/// call may take another branch once the unknown is solved, so parts of it
/// that differ now don't tell it from another call.
pub(super) fn waits_for_unknown(g: &Unifier<'_>, v: &Value) -> Result<bool> {
    let mut next = matched_on(g, &force(g, v.clone())?);
    for _ in 0..WAITS_DEPTH {
        let Some(arg) = next else { return Ok(false) };
        g.machine.budget.step()?;
        let arg = force(g, arg)?;
        next = match &arg {
            Value::Neutral(Head::Meta(m), _) => return Ok(!frozen(g, *m)),
            Value::Neutral(Head::Def(_), _) => match matched_on(g, &arg) {
                // Not a `match` (`?x ≤ 3`, a native): any of its arguments.
                None => return blocked(g, &arg),
                further => further,
            },
            _ => return Ok(false),
        };
    }
    Ok(false)
}

/// How many calls down [`waits_for_unknown`] looks. Calls that wait are
/// compared by recursion on the native stack, others on the work list, so a
/// chain of thousands must not count as waiting at every level.
const WAITS_DEPTH: usize = 16;

/// The argument that stuck call `v`'s case tree matches on first; `None` for
/// anything else, a definition with a native implementation included.
fn matched_on(g: &Unifier<'_>, v: &Value) -> Option<Value> {
    let Value::Neutral(Head::Def(id), spine) = v else {
        return None;
    };
    matched_in(g, *id, spine)
}

/// The argument that definition `id`'s case tree matches on first, of those in
/// `spine`, as [`matched_on`] says.
fn matched_in(g: &Unifier<'_>, id: DefId, spine: &Spine) -> Option<Value> {
    let arity = g.def(id).arity();
    if spine.len() != arity || g.env.builtins().native(id).is_some() {
        return None;
    }
    let tree = Term::peel_lams_rc(body_seen(g, id)?, arity);
    let (Term::Case(ix, ..) | Term::NumCase(ix, ..)) = &*tree else {
        return None;
    };
    match spine.get(arity.checked_sub(1 + ix)?)? {
        Elim::App(arg, _) => Some(arg.clone()),
        _ => None,
    }
}

/// `v` read back and evaluated again, with every solution so far put in:
/// a computation stuck on an unknown solved since takes its steps.
pub(super) fn afresh(g: &Unifier<'_>, level: usize, v: &Value) -> Result<Value> {
    let env: Vec<Value> = (0..level).map(Value::var_unmarked).collect();
    eval(g, &env, &crate::check::quote_folded(g, level, v)?)
}

/// Whether `v` may be a definition stuck on an unknown that has been solved
/// since: a call of one with an argument that is a solved unknown (or `k +`
/// one), or such a call itself, [`BLOCKED_DEPTH`] calls deep at most.
/// [`force`] replaces a solved unknown only at the head, so such a call
/// stays stuck, though it reads back with the solution in: `pick ?b 5`,
/// with `?b` solved with `True` after `pick ?b` was applied to `5` (or `x
/// + y` through an `Add` dictionary solved late), prints as what it should
/// compute to, yet doesn't unify with it. [`afresh`] lets it compute. Or
/// whether `v` waits for such a call further down ([`waits_on_stale`]).
pub(super) fn stale(g: &Unifier<'_>, v: &Value) -> Result<bool> {
    Ok(stale_within(g, v, BLOCKED_DEPTH)? || waits_on_stale(g, v)?)
}

/// Whether what `v` is stuck on in the end is a native's call on an unknown
/// that has been solved since: `first (keep (f (3 ≤ ?x)))` once `?x` is
/// solved. A call of a function unfolds again by itself once anything is
/// solved (`Kept::stuck_at` in the kernel's `value.rs`), but a native's on an
/// unknown was never a [`Value::Call`], which has an unfolding: it stays stuck
/// in the argument, and so does all that waits for it (SW-8777).
///
/// As [`waits_for_unknown`], this follows only the argument each call is
/// stuck on, or for a native the first that is itself such a call. It
/// follows the calls as they are written, and computes nothing.
fn waits_on_stale(g: &Unifier<'_>, v: &Value) -> Result<bool> {
    let mut at = force(g, v.clone())?;
    for _ in 0..STALE_DEPTH {
        let (Value::Neutral(Head::Def(id), spine) | Value::Call(id, spine, _)) = &at else {
            return Ok(false);
        };
        let next = if g.env.builtins().native(*id).is_some() {
            let args = spine.iter().filter_map(|elim| match elim {
                Elim::App(Value::NatAdd(_, base), _) => Some(&**base),
                Elim::App(arg, _) => Some(arg),
                _ => None,
            });
            let mut waits = None;
            for arg in args {
                match arg {
                    Value::Neutral(Head::Meta(m), _) if g.meta_solution(*m).is_some() => {
                        return Ok(true);
                    }
                    Value::Neutral(Head::Def(_), _) if waits.is_none() => waits = Some(arg.clone()),
                    _ => {}
                }
            }
            waits
        } else {
            matched_in(g, *id, spine)
        };
        let Some(next) = next else {
            return Ok(false);
        };
        at = next;
    }
    Ok(false)
}

/// How many calls down [`waits_on_stale`] looks. Every pair that differs is
/// looked at, so a chain of thousands compared level by level mustn't be
/// walked to its end at each.
const STALE_DEPTH: usize = 64;

pub(super) fn stale_within(g: &Unifier<'_>, v: &Value, depth: usize) -> Result<bool> {
    let Value::Neutral(Head::Def(_), spine) = force(g, v.clone())? else {
        return Ok(false);
    };
    for elim in spine.iter() {
        let Elim::App(arg, _) = elim else {
            continue;
        };
        let arg = match arg {
            Value::NatAdd(_, base) => &**base,
            other => other,
        };
        match arg {
            Value::Neutral(Head::Meta(m), _) if g.meta_solution(*m).is_some() => return Ok(true),
            Value::Neutral(Head::Def(_), _) | Value::Call(..)
                if depth > 1 && stale_within(g, arg, depth - 1)? =>
            {
                return Ok(true);
            }
            _ => {}
        }
    }
    Ok(false)
}

/// Whether a spine may mention an unknown, solved or not, frozen or not:
/// `false` only if a look at no more than [`MENTION_LOOK`] parts finds
/// none. Closures, glued calls and the like aren't looked into, so they
/// count as mentioning one.
pub(super) fn may_mention_meta(spine: &[Elim]) -> bool {
    let mut look = MENTION_LOOK;
    let mut todo: Vec<&Value> = Vec::new();
    for elim in spine {
        match elim {
            Elim::App(x, _) => todo.push(x),
            _ => return true,
        }
    }
    while let Some(v) = todo.pop() {
        if look == 0 {
            return true;
        }
        look -= 1;
        match v {
            Value::Sort(_) | Value::Nat(_) | Value::Chars(_) | Value::Refl => {}
            Value::NatAdd(_, base) => todo.push(base),
            Value::Data(_, args) => todo.extend(args.iter()),
            Value::Ctor(_, _, fields) => todo.extend(fields.iter()),
            Value::Eq(t, x, y) => todo.extend([&**t, &**x, &**y]),
            Value::Neutral(Head::Var(..) | Head::Def(_), spine) => {
                for elim in spine.iter() {
                    match elim {
                        Elim::App(x, _) => todo.push(x),
                        _ => return true,
                    }
                }
            }
            _ => return true,
        }
    }
    false
}

/// How many parts [`may_mention_meta`] looks at.
pub(super) const MENTION_LOOK: usize = 64;

pub(super) fn blocked_within(g: &Unifier<'_>, v: &Value, depth: usize) -> Result<bool> {
    let spine = match force(g, v.clone())? {
        Value::Neutral(Head::Def(_), spine) => spine,
        // A field of an unknown, `?r.f` (or `?r.f x`, `(?m x).f`): rule 2
        // opens an accessor on an unknown record to this, where without eta
        // it stopped at the call `R.f ?r`, a definition stuck on `?r`. So it
        // counts as that call did, and no further: an unknown applied to
        // arguments only, `?m x`, is solved, not waited for. `force` has put
        // in a solved head, so `m` is unsolved.
        Value::Neutral(Head::Meta(m), spine)
            if spine.iter().any(|e| matches!(e, Elim::Proj(..))) =>
        {
            return Ok(!frozen(g, m));
        }
        _ => return Ok(false),
    };
    for elim in spine.iter() {
        let Elim::App(arg, _) = elim else {
            continue;
        };
        let arg = match force(g, arg.clone())? {
            Value::NatAdd(_, base) => force(g, (*base).clone())?,
            other => other,
        };
        match &arg {
            Value::Neutral(Head::Meta(m), _) if !frozen(g, *m) => return Ok(true),
            Value::Neutral(Head::Def(_), _) if depth > 1 && blocked_within(g, &arg, depth - 1)? => {
                return Ok(true);
            }
            _ => {}
        }
    }
    Ok(false)
}

/// Unifies the outermost layer of `a` and `b`: `false` if they can't be made
/// equal there; otherwise pushes the pairs of parts still to unify.
///
/// The rules for two calls of one definition, which compare their arguments
/// (a recursion as deep as calls are nested in arguments), and the rest are
/// functions of their own, so that this frame, under every level of that
/// recursion, is small.
pub(super) fn unify_step(
    g: &Unifier<'_>,
    level: usize,
    a: &Value,
    b: &Value,
    work: &mut Vec<Task>,
) -> Result<bool> {
    if let Some(answer) = by_rule_i(g, level, a, b)? {
        return Ok(answer);
    }
    if let Some(answer) = calls_step(g, level, a, b, work)? {
        return Ok(answer);
    }
    unify_step_rest(g, level, a, b, work)
}

/// [`unify_step`]'s rules for calls: two calls of one definition, as they
/// are or once a solved unknown at a head is replaced by its solution
/// ([`same_calls`]); otherwise, a fallback for unknowns in arguments that
/// comparing the unfoldings won't solve ([`fill_after_meeting`]). The
/// answer, or `None` to go on to the other rules.
#[inline(never)]
pub(super) fn calls_step(
    g: &Unifier<'_>,
    level: usize,
    a: &Value,
    b: &Value,
    work: &mut Vec<Task>,
) -> Result<Option<bool>> {
    if let (Value::Call(i1, _, _), Value::Call(i2, _, _)) = (a, b)
        && i1 == i2
        && let Some(answer) = same_calls(g, level, a, b, work)?
    {
        return Ok(Some(answer));
    }
    if let Some((a, b)) = solved_calls(g, a, b)?
        && let Some(answer) = same_calls(g, level, &a, &b, work)?
    {
        return Ok(Some(answer));
    }
    if solved_same_call(g, level, a, b)? {
        return Ok(Some(true));
    }
    fill_after_meeting(g, level, a, b, work)?;
    Ok(None)
}

// Filling arguments the unfoldings leave unknown (SW-5454).
//
// An unknown argument that a call's unfolding never reads is solved by
// nothing in the unfolding: `listItemsEnd ?self inner open pair` against
// `listItemsEnd self inner open pair`, where the body takes `pair` apart and
// never uses `self`. While a `match` on an unknown pair stayed stuck, the
// two stuck calls were compared by their arguments ([`same_heads`]), and
// that solved `?self`. Record eta by shape (rule 2, SW-1851) opens the
// `match` on any pair, so the calls compute, `?self` is gone from both
// sides, and only a written implicit got it through.
//
// So when two calls are compared by their unfoldings although their
// arguments would unify by solving unknowns, a [`Task::Fill`] goes under
// the unfoldings' tasks. Once they have all succeeded, each of those
// unknowns (not a proof) still unsolved gets the arguments' solution as
// a fallback ([`fill_arguments`]), which it takes only if it is still
// unsolved when its term is finished (`Elaborator::zonk_reporting`),
// instead of being reported as "can't work out". The fallback is sound
// for this comparison: the unfoldings met with the unknown unsolved, so
// they meet whatever it is, and the arguments' solution is the one
// written. It is only a fallback because the unfolding may still read the
// unknown in part, and a later comparison fix it otherwise:
// `Expr.framed e ?a doc` against `Expr.framed e { a | hoisted = True }
// doc`, where `framed` sets `hoisted` itself, is met by both `a` and the
// argument, and the goal says `a`. So nothing that elaborated before
// changes. A proof is left to `auto` (`Nat.div m d ?ok`, whose unfolding
// never reads `?ok`). Inside the try of the arguments, two calls of one
// definition keep what their own arguments solve
// ([`same_arguments_solving_nothing`]), so an unknown deep in an argument
// is found too. A `Task::Fill` in there gives its fallbacks at once, and
// they stay if the try then fails, so an unknown keeps every fallback it is
// given, and [`fallback`] chooses. Two calls of one definition are found where [`same_calls`]
// tries their arguments; a call of another definition that unfolds a step
// at a time to a call of the first, as in [`meeting`], and a solved
// unknown whose solution is a call, in [`fill_after_meeting`].

/// The unknowns solved in the solution trail since it was `trail` long.
pub(super) fn solved_since(g: &Unifier<'_>, trail: usize) -> Rc<[usize]> {
    g.store.meta_trail.borrow()[trail..]
        .iter()
        .map(|(m, _)| *m)
        .collect()
}

/// A [`Task::Fill`] for `a` against `b` (see "Filling arguments" above),
/// before they're compared by their unfoldings, where they aren't two
/// calls of one definition that [`same_calls`] has seen: a call against a
/// solved unknown whose solution is a call (`?j pair`, with `?j` solved as
/// `x => listItemsEnd self inner open x`), or calls of two definitions, one
/// with an unknown argument, where the other unfolds a step at a time to a
/// call of the first.
#[inline(never)]
pub(super) fn fill_after_meeting(
    g: &Unifier<'_>,
    level: usize,
    a: &Value,
    b: &Value,
    work: &mut Vec<Task>,
) -> Result<()> {
    if !g.machine.glue.get() {
        return Ok(());
    }
    let solved =
        |v: &Value| matches!(v, Value::Neutral(Head::Meta(m), _) if g.meta_solution(*m).is_some());
    let (a, b) = match (a, b) {
        (Value::Call(i1, _, _), Value::Call(i2, _, _)) if i1 != i2 => (a.clone(), b.clone()),
        (Value::Call(..), other) if solved(other) => (a.clone(), force_solved(g, other.clone())?),
        (other, Value::Call(..)) if solved(other) => (force_solved(g, other.clone())?, b.clone()),
        _ => return Ok(()),
    };
    let (Value::Call(i1, s1, _), Value::Call(i2, s2, _)) = (&a, &b) else {
        return Ok(());
    };
    if is_call_field(s1) || is_call_field(s2) {
        return Ok(());
    }
    let (u1, u2) = (unknown_argument(g, s1)?, unknown_argument(g, s2)?);
    let (spine, args) = match (u1, u2) {
        _ if i1 == i2 && (u1 || u2) => (s1.clone(), s2.clone()),
        (true, false) => match unfold_to(g, *i1, b.clone(), UNFOLD_STEPS)? {
            Some(args) => (s1.clone(), args),
            None => return Ok(()),
        },
        (false, true) => match unfold_to(g, *i2, a.clone(), UNFOLD_STEPS)? {
            Some(args) => (args, s2.clone()),
            None => return Ok(()),
        },
        _ => return Ok(()),
    };
    let trail = g.store.meta_trail.borrow().len();
    let same = {
        let _open = ScopedCell::set(
            &g.attempt.argument_checks,
            g.attempt.argument_checks.get() + 1,
        );
        same_arguments(g, level, &spine, &args)?
    };
    let watched = solved_since(g, trail);
    undo_since(g, trail);
    if same && !watched.is_empty() {
        work.push(Task::Fill(level, spine, args, watched));
    }
    Ok(())
}

/// [`Task::Fill`]: two calls' arguments, `s1` and `s2`, whose unfoldings
/// unified (every task above this one succeeded), and the unknowns that
/// unifying the arguments solved when it was tried. If some of those, not
/// proofs, are still unsolved, the arguments are unified again and what
/// that solves them with (if it mentions no unknown) is kept as their
/// fallbacks, the solutions taken back. The calls are equal either way,
/// since their unfoldings are. See "Filling arguments" above.
#[inline(never)]
pub(super) fn fill_arguments(
    g: &Unifier<'_>,
    level: usize,
    (s1, s2): (&Spine, &Spine),
    watched: &[usize],
) -> Result<bool> {
    let mut open = Vec::new();
    for &m in watched {
        if g.meta_solution(m).is_none() && !frozen(g, m) && !meta_mark(g, m)?.is_proof() {
            open.push(m);
        }
    }
    if open.is_empty() {
        return Ok(true);
    }
    // As when it was tried, so that calls of one definition inside keep
    // what their arguments solve.
    let trail = g.store.meta_trail.borrow().len();
    let same = {
        let _open = ScopedCell::set(
            &g.attempt.argument_checks,
            g.attempt.argument_checks.get() + 1,
        );
        same_arguments(g, level, s1, s2)?
    };
    let mut found = Vec::new();
    if same {
        for &m in &open {
            if let Some(solution) = g.meta_solution(m)
                && !mentions_unknown(g, 0, &solution)?
            {
                let ty = type_now(g, m)?.map(|(ty, _)| ty);
                found.push((m, crate::state::Fallback { solution, ty }));
            }
        }
    }
    undo_since(g, trail);
    for (m, fallback) in found {
        g.store.add_meta_fallback(m, fallback);
    }
    Ok(true)
}

/// Unknown `m`'s recorded type with every solution so far put in, and the
/// depth of the context it is a value in ([`Meta::ty_depth`]). `None` if
/// either isn't recorded, or the type may still mention an unknown
/// ([`mentions_unknown`]). A solution mentions no variable but those the
/// unknown is applied to, so the type stays in its context.
///
/// [`Meta::ty_depth`]: crate::state::Meta::ty_depth
fn type_now(g: &Unifier<'_>, m: usize) -> Result<Option<(Value, usize)>> {
    let recorded = {
        let meta = &g.store.metas.borrow()[m];
        meta.ty
            .as_ref()
            .map(|(ty, _)| ty.clone())
            .zip(meta.ty_depth)
    };
    let Some((ty, depth)) = recorded else {
        return Ok(None);
    };
    match quote_at_most(g, depth, &ty, KNOWN_CAP)? {
        Some(t) if !t.subterms().any(|(t, _)| matches!(t, Term::Meta(_))) => {
            let env: Vec<Value> = (0..depth).map(Value::var_unmarked).collect();
            Ok(Some((eval(g, &env, &t)?, depth)))
        }
        _ => Ok(None),
    }
}

/// What to take unknown `m` to be when nothing has solved it: the newest of
/// its fallbacks, unless that is known to be of another type than `m` and an
/// older one is known to be of `m`'s type; then the newest of those. `None` if
/// it has none.
///
/// A fallback is given when a comparison holds, but its solutions are then
/// taken back, and the comparison may be part of one that fails. So a later
/// comparison can give `m`'s type otherwise (`x: ?a` with the fallbacks `True`
/// and `5`, and then `?a := Bool` or `?a := Nat`), and which of two fallbacks
/// fits has nothing to do with which came first or where it was found
/// (SW-8755; `examples/accept/fallback-from-a-failed-try.sw` and
/// `fallback-of-the-type-found-later.sw`).
pub(crate) fn fallback(g: &Unifier<'_>, m: usize) -> Result<Option<Value>> {
    let fallbacks = match &g.store.metas.borrow()[m] {
        meta if meta.solution.is_none() => meta.fallbacks.clone(),
        _ => return Ok(None),
    };
    let Some(newest) = fallbacks.last() else {
        return Ok(None);
    };
    if fallbacks.len() > 1
        && newest.ty.is_some()
        && let Some((wanted, depth)) = type_now(g, m)?
    {
        for fallback in fallbacks.iter().rev() {
            if let Some(ty) = &fallback.ty
                && conv(g, depth, ty, &wanted)?
            {
                return Ok(Some(fallback.solution.clone()));
            }
        }
    }
    Ok(Some(newest.solution.clone()))
}

/// `a` and `b` with a solved unknown at either head replaced by its
/// solution, if that makes them two calls of the same definition: `?j x`,
/// solved as `bind (nat ()) k`, against `bind (?p ()) k'`. Compared as
/// calls, by [`same_calls`], as two calls written out are; otherwise
/// [`force`] would unfold both, and an unknown among the arguments (`?p`)
/// would meet what the other call's argument computes to inside the
/// unfolding, not the argument itself. Only while solving from arguments
/// ([`unify_solving_arguments`]): elsewhere [`same_calls`] keeps only a
/// match that solves nothing, so the look costs steps and rarely helps.
pub(super) fn solved_calls(
    g: &Unifier<'_>,
    a: &Value,
    b: &Value,
) -> Result<Option<(Value, Value)>> {
    let solved =
        |v: &Value| matches!(v, Value::Neutral(Head::Meta(m), _) if g.meta_solution(*m).is_some());
    if !g.attempt.solving_arguments.get()
        || !(solved(a) || solved(b))
        || !matches!(a, Value::Call(..) | Value::Neutral(Head::Meta(_), _))
        || !matches!(b, Value::Call(..) | Value::Neutral(Head::Meta(_), _))
    {
        return Ok(None);
    }
    let (a, b) = (force_solved(g, a.clone())?, force_solved(g, b.clone())?);
    Ok(match (&a, &b) {
        (Value::Call(i1, _, _), Value::Call(i2, _, _)) if i1 == i2 => Some((a, b)),
        _ => None,
    })
}

/// Whether `a` and `b`, one a solved unknown whose solution is a call, are
/// calls of one definition whose arguments unify solving nothing: then they
/// are equal. Outside solving from arguments, where [`solved_calls`] doesn't
/// look. The rules after it would force both sides, and forcing a call
/// computes what it is about: `?y`, solved as `List.sumBy reached.toList
/// f`, against that call made again, where `reached` is a search over a
/// closed graph, ran the search once a side (over 600 M steps, SW-6198).
/// At the top level of a comparison only an answer that solves nothing is
/// taken, so what elaborates is the same. Inside an outer comparison of
/// arguments (`argument_checks > 0`), what the arguments solve is left in
/// place for that comparison to collect and take back, as for
/// [`same_calls`]' first rule there.
pub(super) fn solved_same_call(
    g: &Unifier<'_>,
    level: usize,
    a: &Value,
    b: &Value,
) -> Result<bool> {
    let solved =
        |v: &Value| matches!(v, Value::Neutral(Head::Meta(m), _) if g.meta_solution(*m).is_some());
    if g.attempt.solving_arguments.get()
        || !(solved(a) || solved(b))
        || !matches!(a, Value::Call(..) | Value::Neutral(Head::Meta(_), _))
        || !matches!(b, Value::Call(..) | Value::Neutral(Head::Meta(_), _))
    {
        return Ok(false);
    }
    let (a, b) = (force_solved(g, a.clone())?, force_solved(g, b.clone())?);
    let (Value::Call(i1, s1, _), Value::Call(i2, s2, _)) = (&a, &b) else {
        return Ok(false);
    };
    Ok(i1 == i2
        && matches!(
            same_arguments_solving_nothing(g, level, s1, s2)?,
            Arguments::Same
        ))
}

/// [`unify_step`]'s rules for two calls `a` and `b` of the same definition:
/// the answer, or `None` to go on to the other rules.
#[inline(never)]
pub(super) fn same_calls(
    g: &Unifier<'_>,
    level: usize,
    a: &Value,
    b: &Value,
    work: &mut Vec<Task>,
) -> Result<Option<bool>> {
    let (Value::Call(id, s1, _), Value::Call(_, s2, _)) = (a, b) else {
        unreachable!("two calls of one definition");
    };
    if alike_calls(g, a, b) {
        return Ok(Some(true));
    }
    // Two calls of the same definition (`Value::Call`): their arguments
    // first, as for dictionaries below; otherwise their unfoldings, and if
    // the arguments would unify by solving unknowns, a `Task::Fill` under
    // those ("Filling arguments" above).
    let watched = match same_arguments_solving_nothing(g, level, s1, s2)? {
        Arguments::Same => return Ok(Some(true)),
        Arguments::Solving(watched) => Some(watched),
        Arguments::Different => {
            note_numbers_apart(g, *id, s1, s2);
            None
        }
    };
    // Calls of one definition, one written with an unknown for each
    // argument (`f _ _`) and its unfolding stuck on them: the most general
    // instance is the other's arguments. `List.range ?a ?b` unfolds to
    // `List.rangeFrom (?b - ?a) ?a`, which against `List.rangeFrom (n - 1) 2`
    // would read `?b - ?a` against `n - 1` before `?a` is known, and
    // guess `?b := n`; the arguments `2` and `n + 1` say what was written
    // (SW-1379). What they solve is noted as lossy, like any solution made
    // from arguments.
    if (all_unknown_arguments(g, s1)? || all_unknown_arguments(g, s2)?)
        && (blocked(g, a)? || blocked(g, b)?)
    {
        let trail = g.store.meta_trail.borrow().len();
        if same_arguments(g, level, s1, s2)? {
            note_lossy(g, trail);
            return Ok(Some(true));
        }
    }
    // Inside the first rule's comparison of arguments, two calls of one
    // definition whose arguments differ are answered "different" without
    // unfolding them (SW-1506). That comparison is only a shortcut: when it
    // says "different", the calls around it are unfolded and compared,
    // and these two with them where they matter, so nothing is lost but the
    // shortcut. Without this, each level of such calls is compared twice
    // over, once by the arguments of the level around it and once in its
    // unfolding, so `Parse.exactly 35 p` against `Parse.exactly 36 p` takes
    // about 2³⁵ comparisons. Not while solving from arguments
    // (`unify_solving_arguments`): there the comparison of arguments can
    // solve an unknown the unfolding is stuck on, so it is more than a
    // shortcut, and `pick ?b (two 3)` against `pick True (two 4)` needs
    // `two 3` and `two 4` unfolded inside it
    // (examples/accept/unknown-solved-from-call-arguments.sw); there the
    // record of pairs found different ([`CallMemo`]) keeps it linear. A field
    // of a written record is the exception: that is read off, not computed.
    if g.attempt.argument_checks.get() > 0 && !g.attempt.solving_arguments.get() {
        return Ok(Some(alike_written_fields(g, a, b)?));
    }
    if let Some(watched) = watched {
        // Arguments that unify only by solving unknowns, each an `auto`
        // argument still to be found (a dictionary or a proof), where either
        // call takes more than `READ_STEPS` steps to unfold to a head: the
        // arguments' solution is committed, as the rule for calls of unknown
        // arguments above commits its, and counted as lossy; it is not the
        // `Task::Fill` fallback below, which only applies if nothing else
        // solves the unknown. Calls of one definition with unifying
        // arguments are equal, and the unfoldings would compute what the
        // calls are about (`Set.sumBy (chain.reachable [0]) f` with the
        // set's order dictionary still to find, against the same at `Nat`,
        // where `chain` is a closed graph: 435 M steps, SW-6198). Only such
        // unknowns, because nothing computes with a proof, and a dictionary
        // has one instance to find; any other unknown, which a later
        // comparison may still solve otherwise (`f ?x big` against `f 5
        // big` where `f` ignores `?x`, then `?x = 7`), keeps the unfoldings
        // and the fallback. An unfolding that comes within the cap is kept
        // with its call, so the comparison below doesn't compute it again.
        if only_auto_arguments(g, &watched)?
            && !(unfolds_within_read_steps(g, a)? && unfolds_within_read_steps(g, b)?)
        {
            let trail = g.store.meta_trail.borrow().len();
            if same_arguments(g, level, s1, s2)? {
                note_lossy(g, trail);
                return Ok(Some(true));
            }
        }
        work.push(Task::Fill(level, s1.clone(), s2.clone(), watched));
    }
    Ok(None)
}

/// Notes calls of `id` applied to `s1` and `s2`, found different, if a large
/// number is what differs in one of the arguments ([`NumbersApart`]).
#[inline(never)]
fn note_numbers_apart(g: &Unifier<'_>, id: DefId, s1: &[Elim], s2: &[Elim]) {
    let mut memo = g.attempt.call_memo.borrow_mut();
    let Some(apart) = memo.as_mut().map(|memo| &mut memo.apart) else {
        return;
    };
    if apart.is_none() {
        *apart = (s1.iter().zip(s2)).find_map(|pair| match pair {
            (Elim::App(x, _), Elim::App(y, _)) => numbers_apart(g, id, x, y),
            _ => None,
        });
    }
}

/// [`note_numbers_apart`] for one argument of the two calls.
fn numbers_apart(g: &Unifier<'_>, id: DefId, x: &Value, y: &Value) -> Option<NumbersApart> {
    let ((m, a), (n, b)) = (number_in(g, x)?, number_in(g, y)?);
    let added = match (a, b) {
        (None, None) => false,
        (Some(a), Some(b)) if stitchwort_core::value::same_value(&a, &b) => true,
        _ => return None,
    };
    let large = |n: &BigUint| *n > stitchwort_core::budget::COUNTDOWN_OVER.into();
    (m != n && large(&m) && large(&n)).then_some(NumbersApart {
        definition: id,
        numbers: [m, n],
        added,
    })
}

/// The number that `value` is, or that is added in it and to what, as far as
/// that can be read without computing.
fn number_in(g: &Unifier<'_>, value: &Value) -> Option<(Rc<BigUint>, Option<Value>)> {
    let field = match value {
        Value::Call(..) => written_field(g, value).ok()?,
        _ => None,
    };
    match field.as_ref().unwrap_or(value) {
        Value::Nat(n) => Some((n.clone(), None)),
        Value::NatAdd(n, rest) => Some((n.clone(), Some((**rest).clone()))),
        Value::Call(id, spine, _) if g.env.builtins().native(*id) == Some(native::Native::Add) => {
            match &spine[..] {
                [Elim::App(rest, _), Elim::App(Value::Nat(n), _)]
                | [Elim::App(Value::Nat(n), _), Elim::App(rest, _)] => {
                    Some((n.clone(), Some(rest.clone())))
                }
                _ => None,
            }
        }
        _ => None,
    }
}

/// Whether `a` and `b` take a field out of a record, one of them out of a
/// record that is written out, and the fields are exactly alike:
/// `{ p | first = n }.length` and `p.length` (SW-6480). Their records
/// differ, so without this the calls around them would be compared by
/// their unfoldings, and `stream.drop (p.first + 100000000000000)` unfolds
/// a step for each successor of the numeral.
///
/// This only reads what is there: it computes nothing that comparing the
/// arguments didn't (a record that is a solved unknown is applied to its
/// variables), solves nothing, and compares with
/// [`stitchwort_core::value::same_value`], so it can turn a "different"
/// into an "equal" and do nothing else. Fields equal only by computing are
/// left "different".
#[inline(never)]
fn alike_written_fields(g: &Unifier<'_>, a: &Value, b: &Value) -> Result<bool> {
    let (x, y) = (written_field(g, a)?, written_field(g, b)?);
    if x.is_none() && y.is_none() {
        return Ok(false);
    }
    Ok(stitchwort_core::value::same_value(
        x.as_ref().unwrap_or(a),
        y.as_ref().unwrap_or(b),
    ))
}

/// The value of `call` if it takes a field out of a record written out, and
/// so on while that is such a call itself: `p.length` for
/// `{ { p | first = m } | first = n }.length`. `None` if it isn't one.
fn written_field(g: &Unifier<'_>, call: &Value) -> Result<Option<Value>> {
    let mut read: Option<Value> = None;
    loop {
        let Value::Call(id, spine, _) = read.as_ref().unwrap_or(call) else {
            return Ok(read);
        };
        let Some(Elim::App(record, _)) = spine.last() else {
            return Ok(read);
        };
        // A field of a solved unknown (`?r.f`) would be unfolded.
        if let Value::Neutral(_, parts) = record
            && !parts.iter().all(|part| matches!(part, Elim::App(..)))
        {
            return Ok(read);
        }
        let Value::Ctor(d, _, fields) = force_solved(g, record.clone())? else {
            return Ok(read);
        };
        // The projection's arguments are the record type's parameters and
        // the record; a field that is a function may be given more.
        let field = match projection_of(g, *id) {
            Some((of, i)) if of == d && spine.len() == g.data(d).params().len() + 1 => {
                fields.get(i).cloned()
            }
            _ => None,
        };
        let Some(field) = field else {
            return Ok(read);
        };
        read = Some(field);
    }
}

/// How many levels of nested comparisons ([`alike_depth`]) [`alike_calls`]
/// and [`alike_stuck`] let go by between their walks.
pub(super) const ALIKE_EVERY: usize = 32;

/// How deep the comparisons [`alike_calls`] and [`alike_stuck`] are asked
/// in are nested: the open [`nested`] runs, which every way a comparison
/// recurses on the Rust stack goes through once a level (comparing two
/// calls' arguments, through [`unify_in`], as well as hidden and stuck
/// calls' spines), so the count moves by one a level and meets every
/// multiple of [`ALIKE_EVERY`] on the way down.
pub(super) fn alike_depth(g: &Unifier<'_>) -> usize {
    g.attempt.nested_runs.get()
}

/// Whether two calls of one definition are exactly alike
/// ([`stitchwort_core::value::same_value`]): then they unify solving
/// nothing, which is what comparing their arguments would find
/// ([`Arguments::Same`]). The walk keeps its own work list, so two alike
/// chains of calls (`next (next (… x))`, 2,000 deep in 2024 day 22's
/// `part1Correct`, SW-6785) are compared without the recursion of
/// comparing arguments, which takes about 1 KiB of stack a level. Anything
/// not alike goes on to the arguments as before.
///
/// A walk that fails stops at the first difference, but one at every level
/// of a long chain that differs only at the bottom would be quadratic, so
/// it runs only every [`ALIKE_EVERY`] levels of nested comparisons
/// ([`alike_depth`]): alike calls are found at most that many levels down.
#[inline(never)]
pub(super) fn alike_calls(g: &Unifier<'_>, a: &Value, b: &Value) -> bool {
    alike_depth(g).is_multiple_of(ALIKE_EVERY) && stitchwort_core::value::same_value(a, b)
}

/// [`alike_calls`] for two neutral values with one head, which every call
/// site passes as two calls of one definition (`Head::Def`): sealed (a
/// proof, a hidden opaque definition, a member of the group being checked),
/// stuck on a `case` or an unknown, or applied to fewer arguments than the
/// definition takes. [`same_heads`] compares any of those by recursing, and
/// alike values unify solving nothing, whichever way their spines would be
/// compared (a call is alike only to a call of the same definition with
/// alike arguments), so the answer is the same, found without a Rust frame a
/// level (SW-6788, SW-6794). Asked only where `same_heads` recurses: where
/// it pushes the spines onto the work list instead, a walk at each of its
/// steps would be quadratic.
#[inline(never)]
pub(super) fn alike_stuck(g: &Unifier<'_>, a: &Value, b: &Value) -> bool {
    alike_calls(g, a, b)
}

/// Whether every unknown in `solved` is an `auto` argument still to be
/// found (an obligation's unknown) or a proof.
pub(super) fn only_auto_arguments(g: &Unifier<'_>, solved: &[usize]) -> Result<bool> {
    for &m in solved {
        let obligation = (g.attempt.obligations.borrow().iter())
            .any(|ob| matches!(ob.meta.spine().0, Term::Meta(o) if *o == m));
        if !obligation && !matches!(meta_mark(g, m)?, ProofMark::Proof) {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Whether `call` unfolds to a head within [`crate::check::READ_STEPS`]
/// steps.
pub(super) fn unfolds_within_read_steps(g: &Unifier<'_>, call: &Value) -> Result<bool> {
    Ok(crate::check::within_read_steps(g, || force(g, call.clone()))?.is_some())
}
