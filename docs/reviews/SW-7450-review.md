# Review of SW-7450: kernel goals read back as written

Fable, 22 Dec 2026. Branch `lane/SW-7450`, code commit `b5f1c01fac`.
Background: `docs/proposals/kernel-kept-calls.md` stage 1,
`docs/reviews/SW-7434-review.md`.

## Verdict

**Sound. Merge after one decision of Matt's and a doc fix.**

No verdict that says "this term has this type" can change: the goal as
written is convertible with the goal as forced, and every consumer either
evaluates it again or forces before looking. But the change is not free of
narrowing, which the proposal and the lane both said it was:

- **F1 (medium, Matt's):** a program that checks on `main` is refused with
  `E-RESOURCE` on the branch, at the default limits
  (`plain40.sw`, below). The shape is contrived, and the change moves the
  line the other way too (the test's old control, `mix 40 s`, was refused
  and now checks).
- **F2 (low):** the `d²/2` cost is real for goals: kernel time for a
  40-deep match went from 5.5 ms to 42 ms, quadratic where `main` is linear.
  No std file measured moved.
- **F3 (low, fix before merge):** `docs/core.md` and the comment block in
  `check.rs` say only how much is written out changes and that the kernel
  "never writes out an unfolding it doesn't look at". Neither says the
  price: an argument the unfolding would have dropped is now written out,
  and a kept call is unfolded afresh at each level.

## The change

`Ctx::quote_kept` (`crates/core/src/check.rs` 275-277) calls
`quote_as_written` instead of `quote_folded`. The two differ at one point
only, `value.rs` `visit`, 6504-6513: a glued call that steps at once
(`matches_at_once`) is forced when read back folded and kept as the call
when read back as written. Everything else in the read-back is shared.

## 1. Soundness

Consumers of each caller's result, traced in the branch's `check.rs`:

- **`check_case` (1898).** `goal_term` goes to `every_branch_impossible`
  (1931) and `enter_branch` (1976), both of which reach `refine_branch`,
  where it is evaluated in the current environment (2088). That value is
  then: carried through index unification as `scope.extra` (2107, 2120),
  where `unify_index.rs` `solve` (486-491) only substitutes solutions into
  it and never compares it, so whether a branch is impossible, stuck or
  possible does not read the goal; substituted for the scrutinee (2139),
  which has read back as written since SW-7434; and used as the expected
  type of the arm (1978). The `E-PROP-ELIM` test and message (1899, 1967)
  use the value `goal`, not the term.
- **`check_num_case` (2245).** Evaluated (2253), substituted, and the
  expected type of the arm (2259). The default with `x` not a variable is
  checked against the value `goal` itself (2290).
- **`sort_of` (1361).** The term is checked by `check_type` (1362) and only
  its sort is used. The top of the type is forced first (1343), and calls
  at the top were already answered from the head's type (`sort_of_stuck`),
  so the only new case is a call that steps at once inside a `Pi` or
  similar. Its sort is now read from the definition's declared result type
  instead of from its unfolding. These agree: there is no cumulativity
  (`docs/core.md` 22, 66; probes `sort1.sw` and `sort3.sw` are
  `E-UNIVERSE` on both binaries), so a well-typed call and its unfolding
  have one sort. In particular a goal cannot become a proposition, or stop
  being one, by being kept.

So the difference is which of two convertible terms is evaluated. Glued,
`f args` evaluates to the call, which means its unfolding, and everything
that takes a value apart forces first. With gluing off the term evaluates
to the unfolding, as before.

**Sealed definitions and `unfolding`.** A call kept as written is forced
later than before, so I checked that "later" cannot be under different
visibility:

- The transparency set is set once per declaration by a guard
  (`check.rs` 3500, 3584, 3665, 3850, 3906, 3966, 4372, 4562), never inside
  `check`, `check_case` or a branch. The read-back, the re-evaluation and
  every later forcing of a goal happen under the one set.
- A kept unfolding is reused only under the transparency set, gluing mode
  and kernel flag it was computed in (`value.rs` `Kept::fits`, 361-372), so
  a call that does outlive a declaration (in a kept type) is recomputed
  under the set of the time, as on `main`.
- A kept type is not reused under a non-empty set at all: `def_type`
  (`check.rs` 3293-3305) evaluates it again.

`quote_folded` already kept every call that does not step at once, so the
kernel was already exposed to all of the above for those; this change adds
no new kind of exposure.

**Error paths.** An error in `refine_branch` restores the context
(`enter_branch`, 2060-2068), unchanged. A kernel message that shows a goal
may now show the call where it showed the unfolding.

Evidence: the whole soundness set passes; `kernel::kept_calls_still_refuse_false_goals`
passes, including the new `mix 2 s = mix 3 s`; probes `neg-wrong-arm.sw`,
`neg-refl.sw` and `neg-index.sw` are refused, and `pos-right-arm.sw` and
`pos-index.sw` accepted, the same on both binaries (the CLI probes are
refused by the elaborator first, so they say little about the kernel; the
unit test is the kernel evidence).

## 2. Narrowing

**Baseline.** `sw-base` is the main checkout's `target/release/stitchwort`,
built 13:55 on 22 Dec. The binary reports no commit (`0.1.0 (unknown)`).
No file under `crates/` is newer than it, `main`'s `check.rs` 276 still has
`quote_folded`, and the last commit touching `crates/` is the merge
`15fbb87d61` (13:54), so it is `main` at that merge. `sw-lane` is the
worktree's release binary (13:53; only the two test files are newer). The
branch forked at `20bb074d89`, so the baseline also has SW-7448 (pretty,
`nat_add`, elaborator messages), which the lane binary lacks. The kernel
read-back counts below attribute the differences to this change.

### F1. A program accepted on `main` is refused on the branch

`plain40.sw`: a plain match on a `Bool` whose goal is
`Big (ignore True t)`, where `ignore True _` steps at once to `0` and `t`
is a tree with 2^40 nodes that shares its parts (built by 40 nested
`(v => …) (Node u u)` in the type).

| Probe | `main` | branch |
|---|---|---|
| `plain16.sw` | checked; kernel 0.1 ms, read-back 3 nodes | checked; kernel 33.8 ms, read-back 131,074 nodes |
| `plain40.sw` | **checked**; kernel 0.2 ms | **`E-RESOURCE`**, "a value was too large to write out (over 2,000,000 parts)" |

`STITCHWORT_OPEN_COUNTS=1` on `plain16.sw` puts 134,948 nodes at
`quote_as_written@core/src/check.rs:276`, which is `quote_kept`.

Why: read back folded, the call was forced and its argument dropped. Read
back as written, the argument is written out, and a value that shares its
parts is exponentially larger as a term. This is the mirror image of the
case the lane's test celebrates (`mix 40 s`: the unfolding is 2^40 nodes,
the call is small).

How far it reaches:

- It needs an argument that is large only when written out, to a call that
  steps at once and discards it. Arguments that are themselves calls stay
  small: `dup40.sw` (`dup (dup (… Leaf))` with `dup t = Node t t`) checks
  on both.
- For a case on an indexed family the elaborator already reads the goal as
  written (SW-7439) and refuses first on `main` too (`dag40.sw`:
  `E-RESOURCE` on both, raised in `elab::families::check_case`). So the
  branch extends an existing refusal to plain matches and number cases.
- I did not look for the same shape in a hypothesis, where SW-7434's
  substitution has presumably had it since it merged.

Whether this is acceptable is a scope question, Matt's, though D3688 as
written is about proved tools. My recommendation is yes: the refused
shape is one I had to construct, the 14 s to 0 ms gain is on a shape found
in real work, and the elaborator has already made the same trade. The
alternative, if he wants both accepted, is for `quote_kept` to fall back to
`quote_folded` when the as-written read-back runs out of size; that puts
`matches_at_once` back on a kernel path, which the proposal counted as a
simplification.

### F2. The `d²/2` cost, measured for goals

`gen.py` writes `walk (x0: List Nat): Big (cost x0)` as `d` nested matches,
each `[]` leaf at depth `k` returning `base k`, so the leaf compares
`cost [a1, …, ak]` with a number and forces it. `n*` uses
`cost (x :: xs) = Succ (cost xs)`; `w*` adds and subtracts
`tower 3 3 % 7` at each step, so a step costs something.
`check --no-cache --timings=all`, `STITCHWORT_NO_EQUATIONS=1`, `walk`'s
row (steps are the declaration's total, elaborator and kernel):

| Probe | `main` kernel ms / steps | branch kernel ms / steps |
|---|---|---|
| `n10` | 0.1 / 3,689 | 0.2 / 4,318 |
| `n20` | 0.4 / 10,953 | 0.6 / 13,992 |
| `n40` | 1.3 / 36,853 | 2.1 / 50,112 |
| `w10` | 1.2 / 24,296 | 2.4 / 37,527 |
| `w20` | 2.4 / 52,120 | 10.3 / 131,286 |
| `w40` | 5.5 / 119,140 | 42.4 / 488,276 |

The branch grows about fourfold per doubling of depth and `main` about
twofold, as predicted: `main` unfolded one step per level and carried the
result down in the goal term; the branch carries the call and each leaf
unfolds it from the top. With the step limit lowered
(`STITCHWORT_WORK_LIMIT=200000`) `w40.sw` checks on `main` and is
`E-RESOURCE` on the branch, so in principle a declaration within a factor
`d/2` of the 10 billion step limit could be refused. I don't think one
exists.

Two std files, two runs each, kernel ms: `Doc/Places.sw` 94.6 and 90.1 on
`main`, 96.8 and 95.7 on the branch; `Parse/Runs.sw` 661.2 and 665.8 on
`main`, 648.4 and 655.6 on the branch. Node counts identical. No
difference outside noise.

## 3. The changed control

Legitimate. `kernel_read_backs_keep_calls` is about read-backs keeping
calls within a small budget. Its first half is unchanged. The second half
was a control showing where keeping stopped (a call that steps at once was
unfolded, 2^40 nodes, `E-RESOURCE`); it now asserts that this call is kept
too. That is the behaviour the change is for, and the test's name and doc
still describe it. What it lost is any check that a read-back *can* still
refuse; `kept_calls_still_refuse_false_goals` gained the matching refusal
case (`wrongMix`), which is the right place for it.

The test does not cover F1's direction. A unit test pinning what the kernel
now does with `ignore True <shared tree>` would record the trade, whichever
way Matt decides.

## 4. `docs/core.md`

Accurate as far as it goes, and it names the right three read-backs and
why. Not sufficient (F3): after "The result is convertible with the
unfolded read-back's, since a call means its unfolding" it should say what
is given up, in a sentence: an argument a forced call would have discarded
is written out (so a goal can be refused for size that was accepted), and
a call kept through nested cases is unfolded afresh wherever a leaf looks
at it. The comment block at `check.rs` 3234-3260 says "So no verdict
changes, only how much is written out", which is true of type-correctness
verdicts and not of resource refusals; it needs the same sentence.

No stale mention of `quote_folded` for goals remains in `docs/core.md` or
`check.rs`.

## 5. Would the new tests fail without the fix?

- `dead_branch_big_number::a_huge_number_in_a_family_case_goal_is_not_computed_by_the_kernel`:
  yes. Its source with `STITCHWORT_NO_EQUATIONS=1` checks in 0.65 s on the
  branch binary and is killed at 30 s on the baseline.
- `kernel_read_backs_keep_calls`, `stepsAtOnce`: yes by construction: the
  same definition was asserted `Err("E-RESOURCE")` on `main`, where the
  test passes. I did not revert the line and rerun.
- `kept_calls_still_refuse_false_goals`, `wrongMix`: no, and it shouldn't:
  it is a guard that the refusal survives, `E-REFL` either way.

## Tests run (branch, release, 2 threads, `nice -n 19`)

- `-p stitchwort-cli -E 'package(stitchwort-cli) & binary(running) & test(/examples::soundness/)'`:
  1 test, passed (`soundness_examples_fail_for_the_expected_reason`).
- `-p stitchwort-core`, `kernel::kernel_read_backs*`, `kernel::kept_calls*`
  and `read_back` tests: 7 passed.
- `-p stitchwort-cli`, `dead_branch_big_number::`: 5 passed.

## Not checked

- The three hash snapshots (the lane reports no changes; the verifier runs
  them).
- The kernel unit tests against the reverted line.
- F1's shape in a hypothesis (SW-7434's substitution) or in `sort_of`.
- A baseline built from the branch's own fork point; see "Baseline".
- Anything wider than two std files for timing.

## Follow-ups

1. Matt: accept F1's trade, or ask for the fallback.
2. Before merge: the sentence in `docs/core.md` and `check.rs` (F3).
3. A kernel unit test for the discarded shared argument (section 3).
4. Check whether SW-7434's substitution refuses the same shape in a
   hypothesis.

`plain40.sw` is kept as `docs/reviews/repros/SW-7450-shared-argument.sw`.
The other probes were in the review's scratch folder and are described
closely enough above to write again.

# Second review: the fallback for large goals

Fable, 22 Dec 2026, 16:30. Branch `lane/SW-7450` at `52dc58d649`; the new
code commit is `083701e6af`, after `891fd679e5` merged `main`.

## Verdict

**Sound. Merge after one fix (N1).**

The fallback does what it says: where a goal as written is too large, the
kernel reads it back with the very call `main` makes. F1's program checks
again. But size is not the only way the as-written read-back costs more
than the folded one, and the fallback only catches size:

- **N1 (medium; a narrowing, at the default limits):** a call that steps at
  once and drops an argument that is a *lambda whose body is costly to
  evaluate*. Read back folded, the kernel forces the call and never enters
  the lambda. Read back as written, it writes the lambda out, which
  evaluates its body. The term is small, so no size limit is met and the
  fallback never runs. Measured (`docs/reviews/repros/SW-7450-costly-lambda.sw`,
  22 levels): `pick` 4,206 steps and 0.2 ms of kernel time on `main`,
  41,947,264 steps and 855 ms on the branch. The cost is about `10 * 2^n`
  steps for `n` levels (12,148 at 10 levels), so 30 levels pass the 10
  billion step limit: refused on the branch after about 3.5 minutes,
  checked on `main` in a millisecond. I did not run 30 levels (it breaks
  this review's probe limits); with `STITCHWORT_WORK_LIMIT=10000000` the
  22-level file checks on `main` and on the pre-SW-7434 compiler and is
  `E-RESOURCE` ("more evaluation steps than allowed") on the branch.
- **N2 (medium, already on `main`, not this lane's):** the same shape in a
  hypothesis's type has been on `main` since SW-7434, and SW-7455's
  fallback doesn't cover it either: `pick (h: Big (ignore True (u => f22
  Leaf))) (v: Bool)` is 4,564 steps on the pre-SW-7434 compiler and
  167,776,716 on `main` and the branch (1.7 s in the elaborator and 1.7 s
  in the kernel). About 28 levels would be refused at the default limits.
- **N3 (low):** the failed attempt is charged: a goal that falls back costs
  2,000,001 nodes read, about 2.0 M steps and 165 ms of kernel time, where
  `main` takes 3 nodes and 0.2 ms (`many1.sw`: 23,259 steps to 2,023,260).
  It is paid once per goal, not once per nested case (`many4.sw`, 15 case
  nodes: 2,026,953 steps), because the arms are checked against the folded
  term.
- **N4 (low):** the header of `docs/reviews/repros/SW-7450-shared-argument.sw`
  still says the branch refuses it.

One fix covers N1 and N2: in `value::quote_as_written_or`
(`crates/core/src/value.rs` 5729-5746) give the as-written attempt a step
allowance of its own (`Budget::limited`, as the elaborator's
`within_read_steps` does, `crates/elab/src/check/messages.rs` 1282-1295;
2 M steps would match the size limit), and call `otherwise` when the
attempt runs out of *that*, as well as on `Size`. The operation's own step
limit, the stack, the deadline and cancelling stay final, so the answer
still doesn't depend on the machine's speed. That changes the doc comment's
"Only the size limit is a reason to try `otherwise`" and the matching
sentence in `docs/core.md`. With it, what the branch costs over `main` at
any one read-back is bounded (the allowance, about 0.2 s), and N3's bound
becomes the general one. A kernel test like the lane's, with the dropped
argument a lambda over 22 levels and a small `Limits::work`, would fail
without it.

Whether to land that fix in this lane or first on `main` (where N2 already
is) is the orchestrator's call. I would not merge SW-7450 without it: it
adds a second place where a program that checked yesterday can be refused.

## 1. Is F1 fixed?

Yes for size, which is what F1 was. `quote_kept` (`check.rs` 277-282) is
`quote_as_written_or(g, level, value, || quote_folded(g, level, value))`,
and its three callers are unchanged: `sort_of` (1366), `check_case` (1903),
`check_num_case` (2250). `quote_as_written_or` (`value.rs` 5729-5746)
returns the as-written term, or on `ResourceError::Size` with the budget
not exhausted calls the closure, which is the call `main` makes at
`check.rs` 276 (`quote_folded`, with its `force_unglued_first` step,
`value.rs` 5681-5687). So at each caller the term is the as-written one,
whose soundness the first review covers, or `main`'s exactly. The
read-back is a work list (`value.rs` 6063-6079), so a deep argument cannot
run out of stack in the attempt; `Size` is raised at 6094-6099 without
marking the budget exhausted, so the guard at 5741 passes.

What differs from `main` on the fallback path is only the steps the failed
attempt took (N3). New refusals compared with `main`:

- N1 above (steps, not size).
- A declaration with fewer than about 2 M steps left when a goal falls
  back. The look-ahead `foresees_running_out` (`value.rs` 6226-6255) ends
  such a read at once with `Work`, which is not `Size`, so there is no
  fallback; `main` would have read 3 nodes. This is N3's charge and needs
  a declaration already within 0.02% of the limit.
- F2, unchanged (below).

`sort_of`'s fallback has no test of its own; it is the same function.

## 2. F2: narrowing or cost?

I could not build a program for F2 itself that `main` accepts and the
branch refuses at the default limits within this review's probe budget,
and I don't think a natural one exists: it needs `d` nested cases whose
leaves each force a call that costs tens of millions of steps per level, so
that `main` already spends over 2 billion steps (minutes) on the one
definition. The first review's scaled demonstration
(`STITCHWORT_WORK_LIMIT=200000`, `w40.sw`) stands. I tried to multiply N3's
charge instead (many case nodes, each with a too-large goal) and failed
twice through the CLI: nested cases pay once (`many4.sw`), and cases in
argument positions don't reach the kernel with the large goal
(`args8.sw`: no large read-back on either binary). At the kernel's term
level, 5,000 cases as arguments of one application would do it; I did not
write that test.

Plainly: F2 and N3 are costs, not narrowings Matt has to decide. Each needs
a definition already at the edge of the step limit, and the factor is
bounded. N1 is different in kind: the factor is unbounded, the program is
a kilobyte, and `main` checks it in a millisecond. If N1 is not fixed
before merging, it is a narrowing for Matt (D3688's spirit; the kernel is
not a proved tool, but the first review's F1 was held for the same
reason).

## 3. The new test

`kernel::a_goal_whose_call_drops_a_huge_argument_still_checks` passes on
the branch (run with `kept_calls_still_refuse_false_goals` and
`kernel_read_backs_keep_calls`: 3 passed). Without the fallback it must
fail, by reading: `drop 0 t` steps at once, so as written `t` is written
out, 40 doublings of `s` by an applied lambda, 2^40 nodes, `E-RESOURCE`
where the test wants `Ok` for `byCase` and `byNumber`. That is the shape
the first review measured refused through the CLI on the branch before the
fallback. I did not revert the line and rerun; the lane reports that it
did. `wrong` (`drop 0 t = 1`) is asserted `Err("E-REFL")` and gets it: the
fallback's term is `0 = 1`, and the notes of the failed attempt are put
back (`value.rs` 5742-5743), so the error is the comparison's own and not a
leftover `E-RESOURCE`.

It does not cover `sort_of`, or N1's shape.

## 4. The documents

`docs/core.md` (the "Glued calls" paragraph): accurate for what the code
does. It names the three read-backs, both prices (the `d²/2` unfoldings
and the written-out argument), the fallback and that the attempt's steps
stay charged. Two things to add with N1's fix, or now if it is not made:
that writing a kept call's argument out evaluates the bodies of the
lambdas in it, which the folded read-back skipped with the argument; and
that "the kernel writes out no unfolding it doesn't look at, and refining
a context or a goal computes nothing it didn't already hold" is true of
calls only, not of applied lambdas under a binder.

`check.rs` 3265-3300: accurate, with the same omission.

`docs/proposals/kernel-kept-calls.md`: the corrected "Never narrows"
paragraph is right about size and about F2, and wrong by omission about
N1: "So `quote_kept` reads back folded, as before, where the goal as
written meets the size limit" is not enough to restore "only running out
of resources can refuse", since that is exactly what N1 is. The summary's
"The kernel runs `matches_at_once` only in that fallback" is right
(`check.rs` 280 and 3027 are the only calls of `quote_folded`).

The merge `891fd679e5`: `git diff main...lane/SW-7450` for `check.rs`,
`docs/core.md` and `dead_branch_big_number.rs` shows only this lane's
hunks (a word diff of the `core.md` line shows no text of `main`'s lost
but the name `substitute_in`). `main` has since changed
`dead_branch_big_number.rs` again (SW-7454); `git merge-tree` merges it
cleanly, and only `board/tickets.json` conflicts.

## 5. The function-typed goal

Not caused by today's changes: the pre-SW-7434 compiler refuses it too, at
the same place.

`deep-fun-N.sw` is the lane's generator: `pick (v: Bool): Nat -> Big
(ignore True (fN Leaf))`, `fN Leaf` a chain 2^N deep, not shared.

| Probe | pre-SW-7434 | `main` | branch |
|---|---|---|---|
| `deep-fun-14`, `-17`, `-19` | checked | checked | checked |
| `deep-fun-20` | `E-RESOURCE` (size) | `E-RESOURCE` (size) | `E-RESOURCE` (size) |
| `deep-plain-17` to `-20` (no `Nat ->`) | checked | checked | checked |

`STITCHWORT_BIG_READBACK` puts the refusal in the elaborator on all three:
`case_tree_start` → `Ctx::quote_folded` → `check::messages::quote_folded`
(`messages.rs` 1397) → `quote_as_written`, 2,000,001 nodes. The kernel is
never reached. My reading of why (from the code, the 19/20 threshold fits,
not instrumented): under the `Nat ->` the goal's body is a closure, so the
read-back evaluates it and builds the 2^20 chain inside the read, which
passes `READ_STEPS` (2 M, `messages.rs` 1276). The folded read is cut
short (`Ok(None)`, 1413), the as-written read is too large, and the
fallback at 1414-1418 reads folded again under the same `READ_STEPS`, is
cut short again, and ends in the as-written error. Without the `Nat ->`
the chain was built when the type was evaluated, outside the read.

What would fix it: in that fallback, once the as-written read has proved
too large, read folded within the operation's own limits, not
`READ_STEPS` (the allowance exists to prefer the cheaper read, and there
is none left). It is an elaborator ticket of its own, older than today
(`READ_STEPS` is SW-6122's).

What today's changes do still refuse is N1 and N2 above.

## Probes

Binaries: pre-SW-7434 is `narrow/base-c5bc5f25a3` (its `check.rs` has
substitution on `quote_folded`; `d2905f45ce` is not an ancestor); `main`
is the main checkout's release binary of 15:36, so without SW-7454 (tests
and an example only, by its diff stat); the branch's is 16:15, older than
the commit's time stamp but with the fallback in it (the first review's
repro checks on it). `check --no-cache`, 30 s timeouts,
`STITCHWORT_NO_EQUATIONS=1` where a row of `--timings=all` is quoted.

- The six standing probes (`probes-narrow`) and
  `docs/reviews/repros/SW-7450-shared-argument.sw`: checked on all three.
- `fn16`, `fn20`, `fn21`, `fn40` (a function-typed goal over the shared
  tree): checked on all three.
- `lam10`, `lam22`, `lamhyp22`, `many1`, `many4`, `args8`, `deep-*`: as
  quoted above.

## Not checked

- N1 at the default limits (30 levels, minutes), and N2 at 28.
- The new test against the reverted line.
- The soundness set and the hash snapshots again (nothing in the new
  commit changes a verdict path other than through `quote_folded`, which
  `main` runs).
- Timing of std files: N3 only costs where a goal falls back, and the
  first review's two-file comparison predates the fallback.
- A kernel-level program that multiplies N3's charge.
- Whether the elaborator's own as-written reads (`messages.rs` 1334, 1414)
  have N1's shape in goals it prints or refines.

## Follow-ups

1. Before merge: the step allowance in `quote_as_written_or`, with a kernel
   test for a goal and one for a hypothesis (N1, N2), and the two doc
   sentences.
2. Ticket: the elaborator's fallback under `READ_STEPS` (section 5).
3. The repro's stale header (N4).
4. A `sort_of` test for the fallback.

# Third review: an allowance for as-written read-backs

Fable, 22 Dec 2026, 20:25. Branch `lane/SW-7450` at `80aa7de577`; the new
code commit is `1bd9b0e545`.

## Verdict

**Sound, and N1 and N2 are closed. Merge after fixes: T1 is the one that
matters, and is a fix or a decision of Matt's; T2 and T3 are small.**

The accounting is right: I found no way for an attempt's own limit to be
taken for the operation's, or the reverse, and the count of failed steps
cannot pass from one operation to another in any normal run (T3 is the one
abnormal way, and is harmless in practice). `Budget::limited`'s fix changes
no caller on `main`.

What is left is the other side of the trade. The fallback computes every
call that steps at once, so a value that fails its attempt *and* holds a
huge number is now multiplied out where `main` leaves the number alone:

- **T1 (medium; slower without bound than `main`, not than the
  pre-SW-7434 compiler).** Two shapes, both measured:
  - A type that takes over 2 M steps to write, with a huge number in it,
    read back whole (`r3-fun-lam18-tower7`: `h: Nat -> Big2 (ignoreFun True
    (u => f18 0)) (tower 7 3 % 7)`, two arms). `main`: checked, 0.8 s,
    10.5 M steps. Branch: not finished in 30 s. With `tower 6 3`: 0.2 s on
    `main`, 16.9 s on the branch (8.5 s elaborator, 8.4 s kernel).
  - The tier's edge (`r4-arms30-fun-lam18-then-fun-lam12-tower6`): 30
    arms, one hypothesis that fails its attempt in every arm, and another
    that is cheap as written (41,000 steps) and holds `tower 6 3 % 7`.
    After 16 M failed steps the second gets 20,000, fails, and is computed
    in each later arm. `main`: checked, 4.6 s. Branch: not finished in
    30 s. With 2,600 steps in place of 41,000 (`…-lam8-…`): 1.6 s on the
    branch, since it fits in 20,000.

  Neither is refused (words are not steps), so with a larger tower either
  runs until memory ends. By reading, the pre-SW-7434 compiler computed
  the number in both too (it read every hypothesis back folded at every
  branch, which is what SW-7434 was for); I did not rebuild it to measure.
  `main` already has this for a tree beside a number
  (`arms30-one-type`, SW-7455's fallback); the branch widens it from "too
  large as written" to "over 2 M steps, or over 20,000 once 16 M have
  failed". `docs/core.md` says it in one clause ("a huge number beside the
  discarded argument included").

  A fix that keeps both sides, as the elaborator's `quote_or_written`
  already does in three steps (`messages.rs` 1327-1343): give the fallback
  itself the words allowance, and where it runs out of words, read back as
  written within the operation's own limits (what `main` does today), and
  folded without the allowance only if that is too large. In
  `quote_kept` (`check.rs` 277-282) and `Rebuild` (`check.rs` 3026-3031):
  `limited_words(read_words(), || quote_folded(..))`, `None` →
  `quote_as_written`, `Size` → `quote_folded`. Then the branch costs over
  `main` at most the failed attempt and about 50 ms of words per read-back,
  and over the pre-SW-7434 compiler only where both ways are bad. Sound for
  the same reason as before: every one of the reads is a term for the
  value. If it is not made, T1 is Matt's: it is the mirror of N1 (a program
  that checks today in under a second and would not finish), and the
  second review held N1 for that.

- **T2 (low-medium; slower than the pre-SW-7434 compiler, linear, never
  refused).** An attempt that fails on big-number work spends about 50 ms
  and almost no steps, so it never moves `failed_written`
  (`budget.rs` 1383-1386 counts steps only) and the smaller allowance never
  starts. `r5-arms30-digits30-3hyps` (30 arms, three hypotheses that each
  drop a lambda squaring 3 2^30 times): checked, 94,366 steps, 8.8 s
  (4.4 s elaborator, 4.4 s kernel), about 49 ms for each of 180 read-backs.
  `main` does not finish this at all, so it is an improvement, but the
  bound the tier gives for steps is missing for words. Fix: count an
  attempt that fails on words as a whole `WRITTEN_STEPS`, and give later
  attempts a matching fraction of the words (1/100).

- **T3 (low).** `Budget::reset` (`budget.rs` 1287-1297) does not clear
  `failed_written`, and `attempt_written` reads the count to choose the
  allowance even where it will not add to it (1367-1374: `counted` guards
  the addition only). The count outside any operation is 0 unless an
  operation's `Saved` was never restored, which is exactly what `reset` is
  for (a session rewound after a check stopped part way). After that, a
  read-back made outside any operation gets 20,000 steps for the rest of
  the session. Operations are unaffected: `start` zeroes the count (1042)
  and `restore` puts the stale one back (1095). Two lines: clear it in
  `reset`, and choose `WRITTEN_STEPS` when not `counted`.

- **T4 (low, wording).** `docs/core.md` and the proposal say "in one
  operation" without saying that a declaration's elaboration and its kernel
  check are one operation, so they share the 16 M. Measured:
  `r2-arms30-lam18` is 17,044,431 steps, which is 8 × 2 M and then 52
  attempts of 20,000, the elaborator's 22 and all 30 of the kernel's
  (elaborator 308 ms, kernel 12 ms). So how the kernel reads a value back
  depends on what the elaborator read before it in the same declaration.
  That changes no answer, and the step limit was already shared the same
  way, but a kernel check that runs without the elaboration before it
  (an audit, a replay) starts from 0 and can take the other read-back. Say
  so in `core.md`. The proposal's "a definition that close to the 10
  billion could be refused" understates the cost by a little: it is
  18 M and then 20,000 for *every* later failing read-back, so a match
  with 500,000 of them (700 such hypotheses by 700 arms) would be refused
  where the pre-SW-7434 compiler took a few steps each. I know of no
  program near that.

## 1. N1 and N2, and the edges

Closed, measured on the lane's binary (`target/release/stitchwort` of
20:12; it has the fix by behaviour):

| Probe | `main` | branch |
|---|---|---|
| `lam22-goal` | (41.9 M steps, second review) | 2,004,206 steps, 41 ms |
| `lam22-hyp` | 167,776,715 steps, 3.4 s | 8,004,567 steps, 177 ms |
| `lam30-goal`, `lam30-hyp`, `lam30-family-hyp` | `lam30-hyp` not finished in 30 s (250 M steps and counting) | 2.0 M, 8.0 M, 8.0 M steps; under 0.2 s |
| `digits30-goal`, `digits30-hyp` | not run (does not finish) | 6,501 and 8,179 steps; 51 and 199 ms |
| `tree-goal`, `tree-hyp`, `arms30-plain` | | checked; 2.0 M, 23 k, 24 k steps |
| `arms30-fun-and-tower` | | checked, 17.1 M steps, 1.2 s: the tower stays a call |

The edges asked about:

- **Just under and over 20,000 after 16 M failed.** Under: written as
  written, as on `main`. Over: read back folded, as before SW-7434. Both
  are accepted reads; the cost of "over" is T1's second shape.
- **Nested attempts.** The inner cap is the smaller of its allowance and
  what the outer has left (`limited`, `budget.rs` 1331). Where the inner
  one's allowance is the smaller, its overrun is its own (1335); where the
  outer's is, `cap < outer` is false, the error passes up with `exhausted`
  set, and the outer `limited` takes it back. Failed steps are then counted
  only by the outer one. The kernel never nests them: `otherwise` runs
  after `attempt_written` has returned (`value.rs` 5743-5746).
- **An operation with fewer steps left than the allowance.** The cap is the
  operation's limit, so running out is the operation's, `Err(Work)`, final
  (unit test `an_attempt_as_written_gives_up_on_its_own_allowance_only`).
  That is a refusal the pre-SW-7434 compiler would not make, for an
  operation within 2 M steps (0.02%) of its limit, or 20,000 later: the
  second review's residue, unchanged. The same holds inside an elaborator
  `Budget::attempt` with a small limit, where it is a "no" rather than a
  refusal; `main` behaves the same there today (its as-written read is not
  capped at all), so nothing is new against `main`. Not probed.
- **The look-ahead.** `foresees_running_out` (`value.rs` 6236) compares
  with `work_left()`, which is now the attempt's cap, and ends the read by
  spending one more than is left (6104). That goes through `run_out`, so
  `exhausted` is `Work` with `work > cap`, and `limited` takes it back as
  the attempt's own. It charges the whole allowance for a read of 512
  nodes, which is what the read would have cost.
- **The words limit inside other limited reads.** Inside an outer
  `limited_words`, the inner one can never have more than the outer has
  left, so `outer <= words` (1459) always holds and running out is the
  outer's: the error passes through `limited` (which now restores the step
  limit, section 4) and `attempt_written`'s `?`, to the outer one, which
  takes it back. Unit test `an_attempt_as_written_nests_in_a_limited_part`.
  No kernel or elaborator call of `quote_as_written_or` is inside a
  `limited_words` today (`messages.rs` 1334 and 1414 are in the `None`
  arms, after `within_read_work` has returned).

## 2. The accounting

- **Attempt taken for operation?** `limited` takes a stop back only when
  `cap < outer`, `exhausted == Work` and `work > cap` (1335). A deadline,
  cancellation, the stack and frames leave `exhausted` as something else or
  `work <= cap`, and pass through `read?` (1378). `Size` is taken only with
  `exhausted` empty (1377), and the size error does not set it
  (`value.rs` 6092-6096). Words: `limited_words` takes back only its own
  flag `read_words_out` (1455-1468).
- **Operation taken for attempt?** Only if one charge jumps past both the
  cap and the operation's limit, and then the next step fails on
  `work > limit`. No verdict changes.
- **Steps always charged.** `limited` never touches `work`; a failed
  attempt's steps stay (unit test, "charged"). Steps of an operation
  started inside a read would go to `finished_work`, as for any `limited`;
  a read-back starts none.
- **Leaks.** `failed_written` is zeroed by `start` (1042), which
  `operation`, `attempt`, `start_attempt`, `within` and
  `unless_out_of_frames` all go through, and put back by `restore` (1095).
  So an operation's count depends only on the attempts inside it. Each
  checking worker has its own `Budget`, and a cached declaration is not
  checked at all, so neither parallel checking nor a warm cache can move a
  count. Checking order cannot either, with T3's exception. What does vary
  is what "the operation" holds (T4): elaboration and kernel check
  together, or the kernel alone.
- A nested `attempt` starts at 0 and its failures are dropped at its end,
  so the 16 M is per attempt, not per declaration. That loosens the bound,
  and changes nothing else.

## 3. Soundness

Unchanged from the second review's argument: at each caller the term is
the as-written one or `otherwise`'s, both terms for the value. What a
cut-off attempt can leave behind:

- **Glued-call unfoldings.** Kept only whole (`Unfolding::set`,
  `value.rs` 383-389, with its epoch and modes); a call being forced when
  the attempt stops keeps nothing. A finished one is the call's value
  whoever asked.
- **`Unchanged` and `Rebuild`.** The attempt is wholly inside
  `quote_as_written_or`; the caller sees a term or an error
  (`check.rs` 3026-3031), never a part-read. The clean check runs before.
- **`CallMemo`, metavariables.** A read-back compares nothing and solves
  nothing.
- **Notes for reports.** `too_large` and `ran_out_in` are put back
  (1379-1381). `deepest`, the last definition entered and the read-back
  peaks are not; they are only read for messages and statistics.

Mid-evaluation stops that the operation survives are not new to the
kernel (`unless_out_of_frames`, SW-4896) and are everywhere in the
elaborator, on the same machine.

## 4. `Budget::limited`

Agreed: no caller on `main` changes. The old code left the lower limit in
place only where `exhausted` was set on the way out and the stop was not
`limited`'s own; that matters only if something further out then clears
`exhausted` and carries on. `restore` sets the limit from `Saved`, and
`reset` sets it to the maximum, so the only one is an enclosing
`limited_words`. On `main` its three callers (`value.rs`
`quote_shown_within_words`, `pretty.rs` 420-421, `messages.rs` 1308) wrap
plain read-backs with no `limited` inside (the other two have `limited`
*outside*). The lane's `attempt_written` is the first `limited` that can
run inside one.

## 5. `STITCHWORT_READ_WORDS`

Acceptable. It can only move a read-back from one sound term to another,
so at most it changes whether something runs out, as `STITCHWORT_WORK_LIMIT`
already does by design. It is read once for the process, and
`docs/testing.md` now says the kernel's read uses it. Set to 0 it makes
every attempt that touches a big number fall back, which is the
pre-SW-7434 read.

## 6. Documents and tests

`docs/core.md`, `check.rs` 3289-3300, `value.rs` 5710-5734 and the
proposal are right about what the code does, with T4's two sentences to
add, and T1's if the fallback changes.

Tests, by reading (not rerun: the machine was asked to be quiet):

- `kernel::a_call_that_drops_a_costly_lambda_is_not_written_out`
  (`kernel.rs` 2302): 2^30 steps to write under a 50 M limit, so without
  the allowance each of `goal`, `hypothesis` and `sort` is `E-RESOURCE`
  where `Ok` is wanted; it also asserts under 10 M steps, and `wrong` is
  still `E-REFL`. `sort` covers `sort_of`, the second review's follow-up 4.
- `a_costly_lambda_a_call_drops_is_not_evaluated_entering_a_branch`: 30
  levels within 30 s, which `main` fails (`lam30-hyp` above).
- `a_huge_number_is_not_computed_after_many_read_backs_too_large`: guards
  `LATER_WRITTEN_STEPS` not being 0. It would pass without the commit, so
  it is a guard on the design, not a test of the fix. Its comment says
  generating the equations of such a match computes the number: worth a
  ticket if none exists.
- The three unit tests in `budget.rs` cover the allowance, nesting and the
  tier. None covers T3.

## Probes

`docs/reviews/repros/SW-7450-probes.py` (the lane's) and
`SW-7450-third-review-probes.py` (mine: `r3`, `r4`, `r5`). `check
--no-cache --timings=all`, `STITCHWORT_NO_EQUATIONS=1`,
`STITCHWORT_JOBS=2`, 30 s each. `main` is the main checkout's binary of
20:03.

## Not checked

- The pre-SW-7434 compiler on `r3`, `r4`, `r5` (not rebuilt; argued from
  what SW-7434 changed).
- Any test rerun, the soundness set, hash snapshots.
- Which elaborator attempts with small limits reach a `Rebuild` read-back
  (section 1, third edge).
- Whether an as-written read can run out of frames where the folded one
  would not; it would end the operation. I could not think of a term that
  does it without a recursive call, which stays a call.
- The 500,000 read-back case of T4.

## Follow-ups

1. Before merge, or Matt's decision: T1.
2. With it: T2, T3 (with a unit test for each), T4's sentences.
3. Ticket: equation generation computing the number in the many-arms test.
