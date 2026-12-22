# Review of SW-7437: `reread_in` reads back as written

Reviewer: Fable, 22 Dec 2026. Branch `lane/SW-7437`, commit `7a41655a13`
(`crates/core/src/check.rs`, a doc line in `crates/elab/src/kernel.rs`, one
new test in `crates/core/tests/it/rebuild.rs`). This is the move SW-7434
made for substitution ([its review](SW-7434-review.md)); only what differs
is covered here.

## Verdict

**Merge.** No soundness question arises, no narrowing was found, and the
lane's claim of no hash or display change held in every spot check. Nothing
here is Matt's.

## The change

`reread_in` evaluates a value's read-back in an environment. Its only caller
is the elaborator's `families::check_case`, which makes a case's goal again
before entering the branches of a case on an indexed family. The read-back
was `quote_folded`, which forces a glued call that steps at once; it is now
`quote_as_written`, which keeps every call. `Readback::Folded` in `check.rs`
had no other user and is removed.

## 1. Soundness

This is easier than SW-7434, because the kernel's checking path doesn't
change at all:

- `reread_in` is in the kernel crate but nothing in the kernel calls it. The
  kernel's own `check_case` and `check_num_case` read the goal back with
  `quote_kept` (`quote_folded`, `check.rs` line 275), as before. So the
  sentence in `docs/core.md` about a case's goal is still true of the
  kernel, and no spec change is due (D3210 doesn't apply).
- The goal `families::check_case` makes is only what the elaborator
  elaborates each branch against. The `Term::Case` it emits is checked by
  the kernel against the kernel's own goal. A wrong goal here could make the
  elaborator emit a term the kernel refuses, never one it wrongly accepts.
- Index unification, the clash and stuck verdicts and impossible-case
  detection don't read this value: `enter` unifies the constructor's
  indices with `args` (which don't pass through `reread_in`), and the goal
  only rides along in the scope to be substituted (as written, since
  SW-7434). `impossible_case` gets the goal after `enter`, as on main.
- The value is the same up to conversion by SW-7434's argument: a kept call
  means its unfolding, and everything that takes a value apart forces
  first.

Evidence: `examples::soundness_examples_fail_for_the_expected_reason` (the
whole soundness set) passes on the branch. Negative probes in section 2
give the same refusals on both binaries.

## 2. Narrowing (D3688)

Where the two could differ: a goal holding a call that steps at once (in
the environment of the case, so also one that steps only because an outer
match refined its argument) reached the branches unfolded on main, and as
the call on the branch. A consumer that looks at the goal without forcing
could tell: `rewrite`'s search, a hole's display, a mismatch message. The
arm display (`arm_display::root_of`) reads the goal back with
`quote_folded` itself, so it sees what it saw.

Main's release binary (built 10:34, after SW-7434 and SW-7426 were merged;
later merges to main don't touch checking) against the worktree's (built
11:21, after the change at 11:17; confirmed to hold it by the timing
below). `check --no-cache`, `STITCHWORT_JOBS=2`. A local family `V a n`
shaped as `Vec`, `double` and `len2` as functions that step at once on a
constructor.

| Probe | What it leans on | Result |
|---|---|---|
| `p1.sw` t1 | index `double 1` and goal `double 2 = 4`, arm `C x (C y N)` only | same |
| `p1.sw` t2, t3 | goal `double (Succ m) = …` with `m` the index; arm rewrites with a hypothesis about `double n`, and with the unfolding lemma first | same |
| `p1.sw` t4 | two family cases, index `len2 [a, b]` | same |
| `p1.sw` t5 | goal under a binder | same |
| `p1.sw` hd, tl2 | impossible `N` omitted at index `double 2`; result type `V Nat (double m)` from index `double (Succ m)`; `run` prints 7 | same |
| `p2.sw` u1 | family case inside a list match that makes the goal's `len2 ys` step; `rewrite` against the unfolded shape | same |
| `p2.sw` u2, u3 | `rewrite` whose left side is the unfolded form `Succ (len2 ys)`; recursion through the family | same |
| `n1.sw` f1-f4 | false `byComputing`; missing possible arm (`E-INDEX-STUCK`); wrong arm shape (`E-NONEXHAUSTIVE`); wrong result index (`E-TYPE-MISMATCH`) | same refusals, same text |
| `n1.sw` f5-f7 | `?` holes after one and two family cases, and a `rewrite` that finds nothing: the goal "as written" and "as it computes" | same text |

Every output is the same byte for byte. All positive probes check on both;
all negative ones are refused on both.

## 3. Hashes and display

- `dev term --raw --helpers` on the ten probe declarations of `p1.sw` and
  `p2.sw` (3,250 lines for `p1`): identical on both binaries.
- `dev term --std --raw --helpers` (worktree's std on both) for
  `Vec.getOrShiftRight`, `Vec.getOrShiftLeft`, `Vec.getOrAroundFrom`,
  `Vec.aroundFromShifts`, `Vec.zipWith3`, `Vec.tabulate`, `Fin.toNat`
  (2,817 lines): identical.
- Goal and error text: section 2.

That fits the mechanism: the goal is substituted as written on entering the
branch anyway, and what goes into a checked term is read back separately.
I didn't run the hash snapshots (the lane reports them passing; the
verifier runs them).

## 4. The effect

`pick (m: Nat) (v: V Nat m): Big ((tower 6 3) % 7)` with two arms: 4.6 s on
main, 0.6 s on the branch (one run each). The lane's own probe (`tower 6
5`) halves, 20.4 s to 10.7 s, with the rest in the elaborator's comparison
(`quote_folded` in propagation), which is a separate reader.

## 5. The test

`rebuild::rereading_a_goal_keeps_glued_calls_that_step_at_once` passes. It
asserts the first value (`double 3`) stays the call, which the folded
read-back would have forced, so it fails without the change. The second
value it builds (an equation holding the call) is never looked at: harmless,
and could be dropped or asserted.

## Findings

- **F1 (note).** The kernel's own `check_case` still reads the goal back
  folded, so it forces a call that steps at once in a case's goal once per
  case. Changing it is a kernel change (spec, review, soundness set), and
  the timing above says it isn't what costs here. No ticket unless a probe
  shows it.
- **F2 (trivial).** The unasserted second value in the new test.

## Tests and probes run

- `task test:one -- -p stitchwort-cli -E 'package(stitchwort-cli) &
  binary(running) & test(/examples::soundness/)'`: 1 passed.
- `task test:one -- -p stitchwort-core -E 'package(stitchwort-core) &
  test(/rebuild::rereading_a_goal/)'`: 1 passed.
- Probes `p1`, `p2`, `n1`, `big`, `big6` with `check --no-cache` on both
  binaries, `p1` with `run`, and `dev term` as in section 3.
- Not run: hash snapshots, goal examples, `scan_tests`, `undo::tests` (the
  lane reports them passing), and no application (`aoc/`, `tools/fmt`,
  `games/rogue`): the rolling check covers those.
