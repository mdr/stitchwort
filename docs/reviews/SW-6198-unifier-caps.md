# Review: SW-6198 unifier and read-back caps

Opus review, 7 Dec 2026, of `lane/SW-6198` (commits d66ffc6bd, 2c87d1719),
read only: no builds or tests run.

## Verdict: merge with named fixes

F1 (medium) changes behaviour and should be fixed before merging, or merged
with a follow-up ticket started at once if the orchestrator prefers. F2
and F3 are comment fixes. The rest is notes. Nothing found can reach the
kernel as an unsound term: every new answer of "equal" is true under the
solutions it makes (calls of one definition with unifying arguments are
equal by congruence), and every read-back fallback is convertible. The risk
is the elaborator choosing a different, still well-typed, solution.

## Findings

### F1 (medium): over the cap, `same_calls` commits the arguments' solution, which is not a fallback and is never taken back

`crates/elab/src/unify.rs:2260-2266`.

Before this lane, two calls of one definition whose arguments unify only by
solving unknowns were compared by their unfoldings with nothing solved, and
the arguments' solution was kept only as each unknown's *fallback*
(`Task::Fill`, `fill_arguments`): taken at zonk time, and only if nothing
else had solved the unknown. The comments at `same_arguments_solving_nothing`
and "Filling arguments" say why: solving from the arguments can choose a
different solution from the one the unfoldings (or a later constraint)
would, which changes elaborated terms. Their example is `Expr.framed e ?a
doc` against `Expr.framed e { a | hoisted = True } doc`: the arguments say
`?a := { a | hoisted = True }`, the goal says `a`.

Now, when either call takes more than 2 M steps to reach a head, the
arguments' solution is made a real solution at once. "Noted as lossy" does
not make it a guess that is undone: `Attempt::lossy` is "Only counted
(`unify::solved_lossily`, for `queue.rs`), never acted on"
(`crates/elab/src/state/attempt.rs:179`). So the brief's "marked as a
guess, like the unifier's existing fallback" is not what happens: it is like
the `all_unknown_arguments` rule just above (commit and count), not like
`Task::Fill`; and that rule is limited to calls whose unfolding is blocked,
where the unfoldings can't decide anyway.

Scenarios, each only when a call's unfolding costs over 2 M steps:

1. **New error.** `f ?x big` against `f 5 big`, where `f` ignores its first
   argument and `big` is slow. Before: the unfoldings meet, `?x` stays open,
   a later constraint `?x = 7` solves it, and the fallback `5` is dropped.
   Now: `?x := 5` at once and the later constraint fails with a mismatch.
2. **Silently different program.** The same, but nothing later constrains
   `?x` except a use elsewhere in a computational position (an implicit
   that a program reads). Before and after, `?x` ends as `5` only if
   nothing else solved it; but where the unfoldings themselves would have
   solved it (the `Expr.framed` case: unfolding meets `?a` against `a`),
   before it got `a`, now `{ a | hoisted = True }`. Both are well-typed, so
   the kernel accepts either: this is the one way the change can put a
   different, unchecked choice into a program. Rare, but it is exactly the
   class the existing design avoids.
3. **Instance dictionaries are the safe case.** In the lane's probe the
   unknown is the set's order dictionary, still to be found by instance
   search. There a different choice is caught: the queue's item for the
   placeholder unifies its found instance with the solution
   (`queue.rs:1745-1755`) and reports a mismatch if they differ, rather
   than keeping it silently. (It can still turn a success into an error,
   where two different dictionaries give equal values, but not a silent
   change.)

Fix: commit over the cap only when every unknown the arguments solve
(`watched`) is one whose own filling rechecks the solution: an instance
placeholder (or a proof, which nothing computes with). Otherwise keep the
old path (`Task::Fill` and the unfoldings). That keeps both probes (the
`inline` case solves a dictionary; the `named` case goes through
`solved_same_call`, which solves nothing). If no ready predicate tells
instance placeholders apart, the alternative is to put the pair aside
(`Task::Later`) with the `Task::Fill` fallback, rather than commit, and
compare by arguments solving nothing once something else has solved the
unknowns. Add an accept example for scenario 1 with a slow `f` (a call
that takes, say, 3 M steps) to pin it.

### F2 (low): comments overstate what F1's path does

`crates/elab/src/unify.rs:2249-2259`: "the arguments' solution, which the
`Task::Fill` below falls back to, without the unfoldings first" reads as if
the solution stays a fallback; it becomes the solution. Say it is
committed, as the `all_unknown_arguments` rule's is, and why that is safe
for the unknowns F1's fix admits.

### F3 (low): `solved_same_call`'s doc says "solving nothing", which holds only at the top level

`crates/elab/src/unify.rs:2161-2189`. Inside an outer comparison of
arguments (`argument_checks > 0`), `same_arguments_solving_nothing` returns
`Arguments::Same` with what it solved left in place for the outer caller
to collect and take back (its comment at 3155-3158). `solved_same_call`
runs there too (from `calls_step`), so it can answer "equal" having solved
unknowns. This is consistent with `same_calls`'s own first rule at that
level, and the outer caller undoes it, so behaviour is fine; the doc's
"Only an answer that solves nothing is taken, so what elaborates is the
same" should say "at the top level of a comparison".

### Note A: (b) `solved_same_call` is sound for any definition

Answering "equal" for `?y` (solved as `f args`) against `f args'` when the
arguments unify with nothing solved is congruence: it needs no injectivity,
and effects don't matter, since both sides are the same call value of the
same definition with convertible arguments (the kernel's conversion has the
same rule). Unsolved unknowns as arguments: `f ?a` against `f ?a` unifies
solving nothing and is rightly equal; `f ?a` against `f b` would solve
`?a`, so outside a nested comparison it answers no and falls through to the
old rules (`fill_after_meeting` and the unfoldings), as before. Before the
lane the same pair was decided by forcing both sides, which, with
convertible arguments, gives the same answer and solves nothing; the only
difference is that the old path could fail by running out of work (the
point of the change) or by the unifier's incompleteness on the unfoldings.
Its gate on `!solving_arguments` keeps it out of `solved_calls`' territory.
Its cost on a miss is one comparison of arguments with the SW-1506
shortcut armed (`argument_checks + 1`), so nested calls are not compared
twice over; I don't see a blow-up.

### Note B: determinism

The same source elaborates the same way every run. Step counts are
deterministic (`Budget::total_work`), and the cap is a fresh 2 M per read.
The one history dependence is kept unfoldings: a forced call keeps its
unfolding (`value.rs:2866-2882`), including inner calls that finished
before a read ran out, so a second read of the *same* value object resumes
where the first stopped and may come in under the cap. That depends only
on what the elaborator did earlier in the same declaration, which is a
fixed order. Across declarations it can't leak: elaborator unfoldings are
stamped with the meta epoch, `clear_metas` bumps it per declaration, and
the kernel's are in a different mode (`Kept::fits`, `value.rs:316-345`).
Values are `Rc`, so parallel workers don't share them. I found no path
by which the check cache or job count changes the outcome.

What does change: whether a comparison takes F1's path, and whether a
read-back is unfolded or written, now depends on how many steps std's
definitions take. A std change that only speeds up or slows down a
function (lazy natives, say) can flip an elaborated term between its two
convertible forms, so hashes can move, and (until F1 is fixed) flip which
solution an unknown gets. The size fallback already had this dependence on
node counts; steps are more volatile. Worth a line in the performance log
or `docs/core.md`'s notes on read-backs; not a blocker.

### Note C: (c) callers of `quote_or_written` that now get a written term past 2 M steps

I read every caller (list below). None needs the full normal form for
soundness, and none prints a goal that must round-trip: goals go through
`quote_folded`, which this lane doesn't touch. The effects are
incompleteness, in the direction the size fallback already accepted:

- `omega.rs:2982` (`recomputed`): a stuck call that is slow to recompute is
  now an atom (`written` → `None`) where it used to be recomputed. omega
  can fail on a goal whose atom took 2 M to the work limit to compute.
- `omega.rs:2584-2590`, `2625-2626`, `2639-2640`, `2672-2673`, `2734-2736`,
  `2790-2793`, `3942-3946`, `4144-4156`: syntactic `matching::same` on two
  read-backs. Mixed forms (one written, one unfolded) compare unequal. By
  Note B, two reads of one shared value can differ (the first runs out, the
  second resumes and finishes), so e.g. a division can be recorded twice as
  two atoms. Weaker, not wrong.
- `equations.rs:5518`, `5526` (`mentions_computation`): a written form
  mentions calls, so the answer errs towards "mentions computation", the
  conservative side.
- `effects.rs:4184-4196`, `5653`, `interfaces.rs:1587` (`has_unsolved`):
  a written form shows unknowns in arguments that the normal form might
  have computed away (`const 3 ?m`), so these err towards "an unknown is
  still there" (wait, or not generalise). Conservative; at worst a "can't
  work out" where an unknown truly didn't matter.
- Terms built into elaborated output (`calc.rs:109`, `check.rs:4140`,
  `check.rs:4865`, `pipe.rs:132`, `bind.rs:454`, `named.rs:903`,
  `facts.rs:445/539/991/1812/1949`, `auto.rs:771/922/1166/1269`,
  `cases.rs:1974/2278/2310/2335/2768/2843`, `families.rs:221`,
  `numbers.rs:1728`, `literal_facts.rs:104-105`, `rows.rs:293`,
  `defaults.rs:538/608/1015`, `equations.rs:2896/3056/6062/6502`,
  `goals.rs:2696/2700`, `effects.rs:660/4471/4495/4625/4632`,
  `rewrite/under.rs:652`, `rewrite/repeatedly.rs:636/1796`,
  `matching.rs:735/1357/1667/3100`): convertible, so the kernel accepts
  them; the kernel may then do the slow computation itself where it checks
  conversion, which is its business. Hashes change only where a read now
  goes over 2 M steps; the lane reports the snapshots unchanged.

The removals in `matching.rs` (`read_or_written`) and `interfaces.rs`
(`SCAN_STEPS`) are equivalent to the new shared cap: same 2 M, same
fallback, and `within_read_steps` also keeps an earlier `ran_out_in` note,
which the old call sites dropped. Nesting is right: an inner
`within_read_steps` can't raise an outer cap (`Budget::limited` takes the
minimum), and running into the outer one is an error that the outer
`limited` turns into its own `None`.

### Note D: cost of the probe in `same_calls`

`unfolds_within_read_steps` forces both calls before every top-level
comparison of calls whose arguments would solve something. For a cheap
call that is the work the unfolding comparison does next anyway, and it is
kept. For a call over the cap it spends 2 M steps each time the pair is
met, and that top-level work is not kept (inner calls are). Fine at the
probe's 8 M; a declaration that meets many such pairs pays 2 M each.
