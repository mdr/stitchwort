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
