//! The comparison loop: the [`Task`] list a unification works through, its
//! trace, and the driver that runs it.

use super::*;

/// [`unify`] for every pair on the work list.
///
/// A pair that fails while one side is a definition stuck on an unknown is
/// put aside and compared again after the rest, evaluated afresh, if the
/// rest solved anything: the unknown may be solved by then and the
/// definition compute. So `List.rangeFrom (Succ ?hi - ?lo) ?lo` against
/// `List.rangeFrom (n - 1) 2` solves `?lo` from the second arguments, and
/// then `?hi - 1` against `n - 1` solves `?hi` (SW-896). A pair put aside
/// fails for good if nothing was solved since. What a failed comparison
/// solved is kept, as it is when unification fails (callers that try again
/// build on it).
///
/// `mode` is where the comparison starts; a [`Task::Mode`] switches it for
/// the pairs above it on the list ([`push_in_shortcut`]).
pub(super) fn run(g: &Unifier<'_>, work: Vec<Task>) -> Result<bool> {
    let _phase = g.machine.budget.phase(Phase::Unify);
    if g.attempt.call_memo.borrow().is_none() {
        return run_outermost(g, work);
    }
    run_tasks(g, work, false)
}

/// [`run`] for one pair, for a caller that takes back what was solved if it
/// fails, and does nothing else about how it failed: a pair known to fail
/// ("The last pair of a run" below) then fails at once.
pub(super) fn run_undone(g: &Unifier<'_>, pair: Task) -> Result<bool> {
    if g.attempt.call_memo.borrow().is_none() {
        return run(g, vec![pair]);
    }
    let _phase = g.machine.budget.phase(Phase::Unify);
    run_tasks(g, vec![pair], true)
}

/// [`run`] for the outermost comparison, which keeps the record of calls
/// compared ([`CallMemo`]) while it runs. Out of line, so that the frame
/// nested comparisons stand on doesn't hold the record's guard.
#[inline(never)]
pub(super) fn run_outermost(g: &Unifier<'_>, work: Vec<Task>) -> Result<bool> {
    let _memo = Scoped::set(&g.attempt.call_memo, Some(CallMemo::default()));
    let result = run_tasks(g, work, false);
    if result.is_err() {
        keep_numbers_apart(g);
    }
    result
}

/// [`run`]'s work list, taken to the end or to the first pair that differs.
///
/// Every level of a nested comparison stands on this frame (calls compared
/// by their arguments), so what only the trace needs is boxed in
/// [`RunTrace`] and its work is out of line. `undone`: see [`run_undone`].
#[inline]
pub(super) fn run_tasks(g: &Unifier<'_>, mut work: Vec<Task>, undone: bool) -> Result<bool> {
    let mut last: Vec<LastPair> = Vec::new();
    // Only with the proof counters on: pairs of proofs whose tasks aren't
    // done (`close_proof_pairs`).
    let mut proof_pairs: Vec<(usize, usize)> = Vec::new();
    let mut traced = if crate::trace::unify_on() {
        Some(RunTrace::start())
    } else {
        None
    };
    loop {
        if !proof_pairs.is_empty() {
            close_proof_pairs(g, &mut proof_pairs, work.len());
        }
        let Some(task) = work.pop() else { break };
        if let Some(t) = &mut traced {
            t.popped(work.len());
        }
        // A pair of calls compared to the end without failing.
        if let Task::Open(at, a, b) = task {
            record_equal(g, at, (&a, &b), &work);
            continue;
        }
        g.machine.budget.step()?;
        if let Some(t) = &mut traced {
            t.compare(g, &task);
        }
        // The pairs of values are the common task, and the one through
        // which a comparison recurses (calls compared by their arguments):
        // the rest are out of line, so that this frame stays small.
        let same = match task {
            Task::Values(level, a, b) => {
                match last_pair(g, level, (&a, &b), &work, undone)? {
                    Last::Fails => {
                        if let Some(t) = &traced {
                            t.known_different();
                        }
                        // The pairs of calls open here aren't recorded as
                        // different: this one may have failed late, and
                        // beside others it need not.
                        record_last(g, &last)?;
                        return Ok(false);
                    }
                    Last::Watched(pair) => last.push(pair),
                    Last::Not => {}
                }
                match open_calls(g, level, (&a, &b), &mut work)? {
                    Opened::Compare => {}
                    Opened::Different => {
                        if let Some(t) = &traced {
                            t.known_different();
                        }
                        record_different(g, &work);
                        record_last(g, &last)?;
                        return Ok(false);
                    }
                    Opened::Equal => {
                        if let Some(t) = &traced {
                            t.known_equal();
                        }
                        continue;
                    }
                    Opened::Aside => {
                        if let Some(t) = &mut traced {
                            t.known_late();
                            t.pushed(work.len());
                        }
                        continue;
                    }
                }
                let proofs = proof_counts::on() && both_proofs(g, &a, &b)?;
                if proofs && !flexible_head(g, &a) && !flexible_head(g, &b) {
                    proof_pairs.push((work.len(), g.store.meta_trail.borrow().len()));
                }
                if let Some(t) = &mut traced {
                    t.comparing(&a, &b, work.len());
                }
                let stepped = unify_step(g, level, &a, &b, &mut work)?;
                let same = stepped || values_differ(g, level, a, b, &mut work)?;
                if let Some(t) = &mut traced {
                    t.compared(g, level, stepped, same, work.len());
                }
                if proofs && !same {
                    proof_counts::record(g, proof_counts::Kind::UnifyDifferentProofs, 1);
                }
                same
            }
            task => other_task(g, task, &mut work)?,
        };
        if let Some(t) = &mut traced {
            t.pushed(work.len());
        }
        if !same {
            record_different(g, &work);
            record_last(g, &last)?;
            return Ok(false);
        }
    }
    Ok(true)
}

/// What [`run_tasks`] keeps for `STITCHWORT_TRACE_UNIFY`, made only when
/// the trace is on.
pub(super) struct RunTrace {
    /// The depth of the run's first pair.
    base: usize,
    /// How deep each task on the list is, so the trace reads as the tree
    /// of comparisons.
    depths: Vec<usize>,
    /// The depth of the task being done.
    depth: usize,
    /// The pair of values being compared, and how long the work list was
    /// before its comparison added to it.
    shown: Option<(Value, Value, usize)>,
    /// The evaluation steps taken before the task.
    steps: u64,
}

impl RunTrace {
    #[cold]
    #[inline(never)]
    fn start() -> Box<RunTrace> {
        Box::new(RunTrace {
            base: crate::trace::base_depth(),
            depths: Vec::new(),
            depth: 0,
            shown: None,
            steps: 0,
        })
    }

    /// A task taken off a list now `left` long.
    #[cold]
    #[inline(never)]
    fn popped(&mut self, left: usize) {
        self.depths.resize(left + 1, self.base);
        self.depth = self.depths.pop().unwrap_or(self.base);
    }

    #[cold]
    #[inline(never)]
    fn compare(&mut self, g: &Unifier<'_>, task: &Task) {
        self.steps = g.machine.budget.steps_so_far();
        crate::trace::set_here(self.depth);
        if let Task::Values(level, a, b) = task {
            crate::trace::compare(g, self.depth, *level, a, b);
        }
    }

    #[cold]
    #[inline(never)]
    fn known_equal(&self) {
        crate::trace::resolved(
            self.depth,
            "equal (alike, or known from an earlier comparison)",
        );
    }

    #[cold]
    #[inline(never)]
    fn known_different(&self) {
        crate::trace::resolved(self.depth, "different (known from an earlier comparison)");
    }

    #[cold]
    #[inline(never)]
    fn comparing(&mut self, a: &Value, b: &Value, before: usize) {
        self.shown = Some((a.clone(), b.clone(), before));
    }

    /// A pair known to have failed late, its parts put aside again.
    #[cold]
    #[inline(never)]
    fn known_late(&self) {
        crate::trace::resolved(self.depth, "stuck before: its parts put aside again");
    }

    /// The pair [`RunTrace::comparing`] kept, compared: equal by a rule
    /// (`stepped`) or not, and `same` in the end, with the work list now
    /// `after` long.
    #[cold]
    #[inline(never)]
    fn compared(&mut self, g: &Unifier<'_>, level: usize, stepped: bool, same: bool, after: usize) {
        let Some((a, b, before)) = self.shown.take() else {
            return;
        };
        let how = if !same {
            "different"
        } else if stepped && after > before {
            "equal if their parts are"
        } else if stepped {
            "equal"
        } else if after > before {
            "stuck: compared again or put aside"
        } else {
            "equal (set aside)"
        };
        // Not those of its parts, which are pairs of their own.
        let steps = g.machine.budget.steps_so_far().saturating_sub(self.steps);
        let how = match steps {
            0 => how.to_string(),
            1 => format!("{how} (1 step)"),
            _ => format!(
                "{how} ({} steps)",
                stitchwort_core::budget::with_commas(steps)
            ),
        };
        crate::trace::resolved(self.depth, &how);
        if !stepped && same && after > before {
            crate::trace::put_aside(g, self.depth, level, &a, &b);
        }
    }

    /// The tasks the one done added, on a list now `len` long, are a level
    /// below it.
    #[cold]
    #[inline(never)]
    fn pushed(&mut self, len: usize) {
        self.depths.resize(len, self.depth + 1);
    }
}

/// [`run`] before comparing `a` and `b`, if they're calls whose comparison
/// is remembered: whether they're known to differ, or to have failed late
/// (then the parts they put aside are put aside again, and the pair is
/// done); otherwise the pair is noted as open, below the tasks it adds.
#[inline(never)]
pub(super) fn open_calls(
    g: &Unifier<'_>,
    level: usize,
    (a, b): (&Value, &Value),
    work: &mut Vec<Task>,
) -> Result<Opened> {
    if let Some(at) = call_key(g, level, a, b)? {
        if known_equal(g, &at, a, b)? {
            return Ok(Opened::Equal);
        }
        if known_different(g, &at, a, b)? {
            return Ok(Opened::Different);
        }
        if let Some(aside) = known_late(g, &at, a, b)? {
            let trail = g.store.meta_trail.borrow().len();
            let open = open_on(work);
            for (level, x, y) in aside.iter() {
                work.insert(
                    0,
                    Task::Later(*level, x.clone(), y.clone(), trail, open.clone()),
                );
            }
            return Ok(Opened::Aside);
        }
        work.push(Task::Open(at, a.clone(), b.clone()));
    }
    Ok(Opened::Compare)
}

/// What [`open_calls`] found.
pub(super) enum Opened {
    /// Not known: to be compared.
    Compare,
    /// Known to be equal, with nothing to solve.
    Equal,
    /// Known to differ.
    Different,
    /// Known to have failed late: its parts are put aside again.
    Aside,
}

/// [`run`] after the outermost layers of `a` and `b` didn't unify: they're
/// compared again afresh, put aside, or differ.
#[inline(never)]
pub(super) fn values_differ(
    g: &Unifier<'_>,
    level: usize,
    a: Value,
    b: Value,
    work: &mut Vec<Task>,
) -> Result<bool> {
    Ok(if stale(g, &a)? || stale(g, &b)? {
        work.push(Task::Values(
            level,
            afresh(g, level, &a)?,
            afresh(g, level, &b)?,
        ));
        true
    } else if blocked(g, &a)?
        || blocked(g, &b)?
        || waits_for_unknown(g, &a)?
        || waits_for_unknown(g, &b)?
    {
        let trail = g.store.meta_trail.borrow().len();
        let open = open_on(work);
        work.insert(0, Task::Later(level, a, b, trail, open));
        true
    } else {
        note_unfilled(g, &a, &b)?;
        sets_aside(g, level, &a, &b)?
    })
}

/// [`run`]'s tasks other than a pair of values.
#[inline(never)]
pub(super) fn other_task(g: &Unifier<'_>, task: Task, work: &mut Vec<Task>) -> Result<bool> {
    Ok(match task {
        Task::Open(..) | Task::Values(..) => unreachable!("taken by `run`"),
        Task::Proof(level, a, b) => proof_position(g, level, &a, &b)?,
        Task::Fill(level, s1, s2, watched) => fill_arguments(g, level, (&s1, &s2), &watched)?,
        // Put aside, and nothing solved since: they differ, unless the
        // comparison may wait on them.
        Task::Later(level, a, b, trail, open) if g.store.meta_trail.borrow().len() <= trail => {
            note_unfilled(g, &a, &b)?;
            let waits = sets_aside(g, level, &a, &b)?;
            if !waits && !open.is_empty() {
                record_late(g, (level, a, b), &open, work);
            }
            waits
        }
        Task::Later(level, a, b, _, _) => {
            work.push(Task::Values(
                level,
                afresh(g, level, &a)?,
                afresh(g, level, &b)?,
            ));
            true
        }
        // Identical functions unify without solving anything
        // (`same_closure_solved`: a solved unknown is its solution).
        Task::Codomains(_, b1, b2, _) if same_closure_solved(g, &b1, &b2)? => true,
        Task::Codomains(level, b1, b2, mark) => {
            let fresh = Value::var_marked(level, mark);
            work.push(Task::Values(
                level + 1,
                b1.apply(g, fresh.clone())?,
                b2.apply(g, fresh)?,
            ));
            true
        }
    })
}

/// Counts a failing pair, `a` against `b`, if one side's head is an unfilled
/// placeholder, or a definition stuck on one.
pub(super) fn note_unfilled(g: &Unifier<'_>, a: &Value, b: &Value) -> Result<()> {
    if !g.store.mirrors.any_unfilled() {
        return Ok(());
    }
    let is_unfilled = |m: usize| g.store.mirrors.is_unfilled(m);
    let unfilled = |v: &Value| -> Result<bool> {
        Ok(match force(g, v.clone())? {
            Value::Neutral(Head::Meta(m), _) => is_unfilled(m),
            Value::Neutral(Head::Def(_), spine) => {
                let mut stuck = false;
                for elim in spine.iter() {
                    if let Elim::App(arg, _) = elim
                        && let Value::Neutral(Head::Meta(m), _) = force(g, arg.clone())?
                    {
                        stuck |= is_unfilled(m);
                    }
                }
                stuck
            }
            _ => false,
        })
    };
    if unfilled(a)? || unfilled(b)? {
        Stats::bump(&g.stats.met_unfilled);
    }
    Ok(())
}

/// Notes the solutions made since the trail was `trail` long as made by
/// comparing two calls' arguments (`Attempt::lossy`).
pub(super) fn note_lossy(g: &Unifier<'_>, trail: usize) {
    let made = g.store.meta_trail.borrow();
    if made.len() > trail {
        g.attempt.lossy.borrow_mut().extend(
            made[trail..]
                .iter()
                .enumerate()
                .map(|(i, (m, _))| (*m, trail + i)),
        );
    }
}

/// Whether metavariable `m`'s solution, as it now is, was made by comparing
/// two calls of a definition by their arguments, as far as that is noted
/// (`Attempt::lossy`): for a count, as `false` doesn't say that it wasn't.
pub(crate) fn solved_lossily(g: &Unifier<'_>, m: usize) -> bool {
    let trail = g.store.meta_trail.borrow();
    let Some(at) = trail.iter().rposition(|(solved, _)| *solved == m) else {
        return false;
    };
    g.attempt.lossy.borrow().contains(&(m, at))
}

/// Unification still to do.
pub(super) enum Task {
    Values(usize, Value, Value),
    /// Two values at a proof position, which the kernel skips
    /// ([`proof_position`]).
    Proof(usize, Value, Value),
    /// With the binder's proof mark, for the fresh variable.
    Codomains(usize, Closure, Closure, ProofMark),
    /// A pair put aside ([`run`]), with the length of the trail then and
    /// the pairs of calls whose comparison was open ("Pairs that failed
    /// late" below).
    Later(usize, Value, Value, usize, Rc<[OpenCalls]>),
    /// Below the parts of a pair of calls of one definition still being
    /// compared: if the comparison fails while this is on the list, so did
    /// that pair ([`CallMemo`]).
    Open(ShapeKey<CallKey>, Value, Value),
    /// Below the parts of two calls compared by their unfoldings: their
    /// arguments, and the unknowns that unifying those solved when it was
    /// tried, to give fallbacks ([`fill_arguments`]; "Filling arguments"
    /// below).
    Fill(usize, Spine, Spine, Rc<[usize]>),
}

// Two calls of one definition are compared by their arguments first, then
// by their unfoldings, and the unfoldings usually contain the arguments
// again: `Parse.exactly 35 p` against `Parse.exactly 36 p` compares the
// calls of the next level down once in the arguments and once more in the
// unfoldings, and so on down, about 2³⁵ comparisons in all. Outside solving
// from arguments, `unify_step` answers "different" for such a nested pair
// at once, inside a comparison of arguments (SW-1506), which is only a
// shortcut there. While solving from arguments it is more than that, so
// there the outermost comparison keeps a record of the pairs of calls found
// different in it instead, and a pair met again is answered at once: each
// pair is compared once, and the chain takes a step per level (SW-1521).
// The pairs are found again by their shapes (as `same_stuck_trees` finds
// pairs found equal), not their addresses: a call in a closure's body is
// built anew each time the closure is applied.
//
// Why it can't change an answer: a comparison is a function of the pair,
// the level, the mode, what has been solved and put aside, and the context
// the outermost comparison set up (`Attempt::pending`, `solving_arguments`,
// `awaited_helpers`; each entry point that sets them starts a record of its
// own). What has been solved is told by the last solution on the trail
// (`MetaStore::solved_state`), so a pair is found again once what was solved
// since has been taken back. A pair is recorded only if it failed with
// nothing solved or put aside since its comparison started, so comparing it
// again from there would fail the same way and leave
// nothing behind, which is what answering at once does. Only while no pair
// may wait (`Attempt::waiting` empty, as everywhere but the outermost
// comparison of `unify_waiting`): there a failing part can be set aside.
// A pair is recorded when the comparison it is part of fails: the work list
// is depth first, so the pairs whose `Task::Open` is still on it are those
// the failing part belongs to, and each on its own would have taken the
// same steps to the same failure. So a pair met again fails the whole
// comparison at once, as that failure did, rather than answering `false`
// for the pair alone (which [`run`] could still put aside as blocked). The
// record ends with the outermost comparison.
//
// Unfoldings kept from before (SW-8710). The solutions aren't quite all that
// was solved. A call's stuck unfolding is made again once anything is solved
// (`Kept::stuck_at` in the kernel's `value.rs`, SW-8755), but a value already
// taken out of one, a definition stuck on its arguments, stays as it was, and
// `stale` and `afresh` mend that only where `stale` looks. Once anything is taken
// back every unfolding is made anew (`MetaStore::meta_epoch`), so the same
// solutions can then give another answer, and a pair found different before has
// to be compared again:
// `examples/accept/calls-compared-again-after-undo.sw` was refused. So whether
// anything has been solved since solutions were last taken back
// (`MetaStore::epoch_adds_nothing`) is part of what a pair is filed under.
// For any one state of the solutions something has only until the first undo
// after the last of them was made, so a pair is compared at most twice where
// it was once, and the chain above still takes steps in proportion to its
// length. (`TreeMemo`, in the kernel's `value.rs`, is filed under the
// `meta_epoch` itself.)
//
// Pairs found equal (SW-8584). A pair that unified with nothing solved or put
// aside does so again, and leaves nothing behind, so it is recorded too, and
// skipped when it is met again. The calls of a handler run under its
// abilities each carry the row they are in, `Effect.rowOp …`, in several
// arguments: compared by the arguments at every level and again in the
// unfoldings, one such pair was compared 119,000 times in the proof of a wrong
// rule about a handler of two tests, equal every time.
//
// The rules in force differ within one outermost comparison (`Rules`): inside
// a comparison of arguments the same field of two records isn't compared by
// the records, where first-order solving pairs last arguments record eta is
// off, and while an abstracted solution is checked nothing more is abstracted.
// A pair that fails there can be equal a level up, so every answer, equal or
// different, is filed under the rules it was found by. Whatever new switch a
// rule reads belongs there too, unless its entry point starts a record.
//
// Pairs that failed late (SW-7990). A part that differs while one side is
// stuck on an unknown is put aside (`Task::Later`) and fails only when the
// rest of its run is done and has solved nothing. By then every
// `Task::Open` above it has been taken off the list, so the pairs of calls
// it was part of were never recorded, and each was compared in full every
// time it was met: once in the arguments of the calls around it and once
// more in their unfoldings, at every level (two handler trees over a stuck
// `match` took 110 million steps to be found different). So a part put
// aside keeps the pairs open at that moment, and when it fails for good
// each of those that has solved nothing since it was opened is recorded
// as failing late, with the parts put aside while it was open. Such a
// pair met again isn't compared: its parts are put aside again, at the
// bottom of the run that met it, which is all that comparing it would
// leave behind (the rest of it unified solving nothing, as the record
// requires). They fail when that run ends if nothing has been solved,
// and are compared afresh if something has, exactly as if the pair had
// been compared again; the pairs open around them are recorded in turn.

// The last pair of a run (SW-8596). A pair that solves something before it
// fails is in none of the records above, since comparing it again would leave
// those solutions behind. Where two calls' arguments are compared
// ([`same_arguments`]) nobody sees them: the caller takes them back. So the
// arguments of two stuck handlers failed, were taken back, and were compared
// again from the same state in the calls' unfoldings, at every level: the
// proof of a wrong rule about a handler of three tests took 582 million steps
// to be refused, one comparison of 2.3 million being made fourteen times in
// each of the larger ones.
//
// A pair met when nothing else is left on the list (but [`Task::Open`] and
// [`Task::Fill`], which do nothing unless all above them succeeds) is
// compared as if it were a run of its own: no other part can solve what one
// of its parts waits for. So if the run fails, a run of that pair alone
// fails, from the state the pair was met in. That is recorded, whichever way
// it failed, late or at once, and whatever it solved. It is used where the
// pair is again the last of its run and the run's caller undoes it
// ([`run_undone`]): the run fails, as it would have.
//
// The same state is the same solutions, constraints put aside and rules
// (`LastKey`), and the same unfoldings kept ("Unfoldings kept from before"
// above). A pair is recorded, and a record used, only while nothing has been
// solved since solutions were last taken back: that is so after every undo,
// which is where the pairs met again are. What an undo doesn't take back, a
// constraint put aside or a fallback given, keeps a pair out of the record.
