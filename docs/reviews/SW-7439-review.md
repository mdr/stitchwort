# Review of SW-7439: family-case goals read back as written

Reviewer: Opus (paper lane), 22 Dec 2026. Branch `lane/SW-7439`, commit
13524c414e, against `main` (merge base f5007cfe44).

**Verdict: merge.** No fixes needed. Two checks for the verifier below
(reject/goals example kinds, project hash snapshots), since the change
moves terms and one message.

## What changed

- `families::enter` reads the goal back with `kernel::reread_in` over the
  identity environment (`Readback::AsWritten`) instead of in the same
  `kernel::reread` (`Readback::Unfolded`) call as the context, the
  parameters, the indices and the constructor's result. The context is
  still read back unfolded.
- `head_unknowns` forces a data type's arguments with `force_solved`
  (solved metavariables replaced, glued calls kept) instead of `force`.
- A 30 s-bounded test with `tower 7 5` in a family case's goal.
- Prelude hash snapshot: 15 declarations (and their `%match` helpers) move.

## 1. Soundness and acceptance

**Nothing after `enter` compares the goal in a way that needs it unfolded.**

- The index unifier (`crates/core/src/unify_index.rs`) touches
  `Scope::extra` in one place only, `solve`, which substitutes into it
  (with `check::substitute`, itself `Readback::AsWritten`). It never
  compares or inspects it. `enter` pops it back out afterwards. So the
  lane's claim holds, and the comment it added is accurate.
- After unification the goal goes through `substitute_folded` (as written,
  as before) and is returned as `Entered::Solved(goal)`. From there it is
  the expected type for the arm (`case_branch`), for `impossible_case` /
  `refute_equation` (which use it as the type of a built proof, not by its
  shape) and for `check_for_errors`. These are the same consumers the
  non-family case path has fed as-written goals since SW-7437, so a glued
  call in an expected type is already exercised there.
- `empty_case` passes `Sort(Prop)` as the goal: unaffected.
- The kernel still re-reads a case's goal computed (SW-7437's F1, now
  SW-7444), so what the kernel accepts is unchanged; only the elaborator's
  term moves, by a kept call against its computed form (section 2).
- Solved metavariables: `Rebuild` sends a solved-meta head to the read-back
  path in both modes (`head_applied` is false for a solved meta), so the
  goal is still zonked. Not needed anyway, since the unifier never compares
  it.

**Probes** (main's release binary, built 11:58 from b30dd892c3, against the
worktree's, built 12:26 from the lane's head). All accepted by both, with
identical output:

| Probe | What the arm must see through |
|---|---|
| goal `Box (double 2)`, arms return `four: Box 4` | a call in the goal that steps at once |
| goal `Fn True` (`Fn: Bool -> Type`, `True => Nat -> Nat`), arms are lambdas | a type-level call computing to a function type |
| goal `Len m`, arms `True` / `x` | goal computed only after the index is solved |
| goal `Box (double m)`, arm `(MkBox: Box 0)` | call over the solved index |
| `double m = m + m` by `byComputing` per arm | computing through the substituted goal |
| `m * 0 + k = k`, arm `rewrite Nat.mulZero m` | `rewrite` in an arm |
| goal `Pair (Len m) (Box (double m))` via a definition | nested type-level calls |
| nested family match on `V Nat (double m)` | index that is a call |
| clauses `p9` with `Box (double 3)` parameter | clause form, recursion |
| goal `Shape m` → record literal / list literal | literal checked against a call computing to a record or `List` |
| goal `Vec Nat (double 1)` with bracket literals | `Vec` brackets |
| goal `Sel (double 1)` / `Sel (double m)` (recursive type function), arms lambdas and a recursive call | Pi type exposed only by computing |

Only difference found, in a reject probe: the mismatch message now names
the goal as written, `expected 'Box (double 2)'` (main: `Box 4`), and
`Box (double 0)` (main: `Box 0`). This matches the non-family path since
SW-7437 and is arguably better (it is what the user wrote). It may move a
`reject` or `goals` example snapshot whose arm is in a family case; the
lane didn't run those and neither did I (suite rule). **Verifier: run the
reject and goals example kinds.**

**Soundness set** on the branch: `examples::soundness_examples_fail_for_the_expected_reason`
passed (1.5 s).

D3688: nothing stopped checking; Vec/Vec.sw, Parse/Runs.sw and
Parse/Reads.sw check on the branch with `--no-cache`.

## 2. The moved hashes

Spot-checked with `dev term --std --raw` (and `--type`) on both binaries:

- `Std.Vec.getOrShiftRight`: main has `Var(2)` where the lane has
  `Def(5395) _ 0 VNil i d` applied: the call kept, where main had its
  computed result (`getOr` on `VNil` gives the default).
- `Std.Relation.reachesMapOrSame.%match1`: the value is identical; the
  helper's **type** (its goal) differs: main has `Data(41) [...]` (the
  unfolded relation), the lane `Def(645) ...` applied, the call kept.
- `Std.Parse.optionalFromNoneAfter.%match1`: the raw term shrinks from 5.3 MB
  to 3.7 MB; the hunks sampled are `Data(..)` nodes in main against kept
  `App(Def ..)` nodes in the lane. I didn't read all 154 hunks.

So the differences are kept calls against their computed form, as claimed.
`hash_stability::examples` passed on the branch with `EXAMPLES` set to the
64 accept examples that declare an indexed family or use `Vec`/`Fin`
(2.9 s): none moved. The lane didn't re-record project hash snapshots;
**verifier: run `hash_stability::projects`** (term-changing lane).

## 3. `head_unknowns`

It decides nothing: its one caller, `note_value_subject`, records a
`MetaSubject` with `note_subject`, read only by `interfaces::value_subject`
for the annotation note of `E-INSTANCE-UNKNOWN-TYPE`. All seven examples
that expect `E-INSTANCE-UNKNOWN-TYPE` give byte-identical output on both
binaries. Losing the note when a type argument is a call that computes to
an unknown (`Set (Id ?m)`) is acceptable: the error itself is unchanged,
only the "annotate this value" hint is missed, and I couldn't build a case
that reaches it in three tries (`Set` needs `Ord` at formation, which
errors first). Not worth a ticket.

## 4. Performance

Load was 20 to 30 during the runs (other lanes), so wall times are noise
(core's elab time ranged 180 to 579 ms between runs). User time, two runs
each, `check --std --no-cache --timings`, `STITCHWORT_JOBS=2`:

| File | main | lane |
|---|---|---|
| Vec/Vec.sw | 3.17, 3.21 s | 3.58, 3.53 s |
| Parse/Runs.sw | 11.14, 10.99 s | 10.45, 11.01 s |
| Parse/Reads.sw | 6.92, 6.87 s | 5.83, 6.59 s |

The Vec figure is the whole prelude load and moves with load; the
deterministic step counts (`--timings=all`, summed over every declaration)
show no regression:

| File | main steps | lane steps |
|---|---|---|
| Vec/Vec.sw | 22,730,864 | 22,681,727 |
| Parse/Runs.sw | 85,884,352 | 84,625,406 |
| Parse/Reads.sw | 51,174,862 | 50,504,822 |

Per moved declaration: the Parse ones drop 1 to 16% in steps
(`runFromThenOkTree` 909,572 → 761,593, `optionalFromNoneAfter`
1,008,888 → 887,894); the Vec ones are flat in steps (±1%) with slightly
more nodes (kept calls are bigger: `getOrZipWith3` 187 → 227). Main's
binary includes SW-7433, which the lane's base doesn't, so the comparison
slightly mixes in that change; it can only flatter main.

## Tests and probes run

- `stitchwort-cli::running examples::soundness_examples_fail_for_the_expected_reason`: pass.
- `stitchwort-cli::tools dead_branch_big_number::*` (3 tests): pass. The new
  test's source on main's binary: killed at 40 s, still checking
  `Probe.pick` (so it fails without the fix).
- `stitchwort-driver::library hash_stability::examples` with `EXAMPLES` = 64
  family/Vec/Fin examples: pass.
- 3 probe files (19 definitions) and the 7 `E-INSTANCE-UNKNOWN-TYPE`
  examples on both binaries; `dev term --raw` on 3 moved declarations.

## Follow-ups

None new. The lane's findings are already filed: SW-7444 (kernel still
computes the goal), SW-7445 (`rename_in` computes a call while solving),
SW-7446 (goal display computes huge numbers).

Nothing here is Matt's: no proved tool's scope, no theorem, no user-visible
language change beyond a message now showing the goal as written.
