# SW-7340: is an n-arm match compiled three times?

Paper lane, 19 Dec 2026 (Fable). No code changed. Measurements are from
main's release binary at `db0675b6f1`, `check --no-cache --timings=all`,
`STITCHWORT_JOBS=2`, `nice -n 15`, one run each unless said.

## Summary

- **The premise is wrong.** The match is compiled **once** for the
  definition. SW-7331's `3n² + 5n + 3` was not three compilations of the
  n-arm match: it was one (n² lookups) plus **n small compilations made by
  equation generation**, one per arm, each of a two-arm match (the arm,
  then `_`) that still visits all n constructors (2n lookups each, 2n² in
  all).
- So there is nothing to cache or pass along: the n later compilations are
  of n different synthetic matches, on purpose.
- **What is left is still quadratic, and it is nearly all of a wide
  match's cost.** Each arm's probe builds and type-checks a case tree with
  a branch for every constructor, n − 1 of them for the `_` arm, whose
  result is thrown away. At 400 arms: the definition 2.6 ms, its equations
  259 ms. At 1,200: 9 ms and 3.0 s.
- **Recommendation:** one small Opus lane (stage 1 below) that skips
  checking the `_` arm's branches in a probe. Estimated −75% of equation
  time on wide constructor matches (400 arms: 259 ms to about 60 ms);
  nothing measurable on ordinary code (matches of a few arms). Statements,
  proofs, messages and hashes unchanged; step counts drop. Worth doing
  only as a cheap tidy-up: it helps hand-written matches of roughly 100
  arms or more on a constructor type, which are rare.

## What runs for `def which (x: Node): Nat := match x with | K0 _ => 0 | …`

Found by a debugger breakpoint on `Elaborator::compile_top` with
backtraces, on a 4-constructor probe, against the same file without the
`def` (590 calls without, 596 with; the six extra are below).

| # | Caller | What is compiled | Times |
|---|---|---|---|
| 1 | `body_in` → `compile_top` (`lib.rs:5704`) | the definition's one row (its parameters, all variables): trivial | 1 |
| 2 | `check_leaf_in` → `matching::in_tree` → `matching::compile` → `compile_top` | the written `match`, all n arms | 1 |
| 3 | `generate_equations_inner` → `equations_of` → `probe_row` → `probe_row_in` → `matching::in_tree` → `compile_top` (`equations.rs:2871`, `3073`, `3193`) | a synthetic match, `match x with \| <arm i's pattern> => %equation-probe \| _ => %equation-probe` | n, one per arm |

No retry fires (`STITCHWORT_RETRY_METRICS`: every site 0), and
`families::deletable`'s recompilation (`lib.rs:8188`) runs only when an
arm was dropped as impossible. The runtime lowering and the kernel's case
tree come from pass 2's term; neither compiles patterns again.

**Why pass 3 exists** (`equations.rs` module doc, "How a statement is
found"): an arm's equation `which (K3) = 3` is stated in the arm's own
variables, so its left side and binders come from "compiling the arm on
its own, as the definition's own `match` would, with a probe for its
body". The probe variable records the context and goal where it is
checked (`equations::probe`, "Its term is never used"). The second arm,
`_ => probe`, is only there to make the synthetic match total. The arm is
deliberately compiled alone, not as the definition's tree refines it
after earlier overlapping arms, so the definition's tree (pass 2) cannot
stand in for it: reusing it would change the statements of overlapping
arms.

**The counts.** Before SW-7331 each compilation asked `pattern_ctor` once
per row per constructor: pass 2 n × n, pass 3 n probes × 2 rows × n
constructors = 2n². Hence 3n². After it: n for pass 2 and a constant
(about 7) per probe, 8n + 3. (The split of the 8 was not traced.)

## Where the time goes

`Probe.Wn.which`, n arms on n constructors (one with a field), type in
another namespace:

| n | definition, elab ms | equations, elab ms | equations, steps |
|---|---|---|---|
| 100 | 0.8 | 17.2 | 175,030 |
| 200 | 1.3 | 66.9 | 690,030 |
| 400 | 2.6 | 259.0 | 2,740,030 |
| 1,200 | 9.2 | 3,015.5 | 24,540,030 |

Steps are exactly 17n² + 50n + 30: 17 steps per (arm, constructor) pair.
With `STITCHWORT_NO_EQUATIONS=1` the 400-arm namespace takes 4.0 ms
instead of 287 ms.

A `sample` profile of the 1,200-arm run (1 ms interval; 2,036 samples
under `generate_equations_inner`):

| Where | Samples | Share |
|---|---|---|
| `probe_row_in` → `in_tree`, checking the probe's tree (`warn_unreachable` → `check_case_tree`: `enter_branch`, leaf, `leave_branch` for each of n branches) | 1,563 | 77% |
| `probe_row_in` → `in_tree`, compiling it (`compile_top` → `compile_rows`, a branch per constructor) | 350 | 17% |
| rest of `probe_row_in` (setting up, reading the shape) | about 60 | 3% |
| `one_equation` (stating and proving the n equations) | 48 | 2% |

So the equations themselves are cheap and linear; the probes are 97%.

**Ordinary code.** At n arms the waste is about 17n² steps: 1,700 at 10
arms, microseconds. `examples/accept/case-tree-chains.sw` (62
definitions): equations 0.9 ms in all. `examples/accept/fin-table-deep.sw`
(64 arms, each pattern a chain of up to 63 `FSucc`s): equations 279 ms
against the definition's 217 ms, but there the cost is the depth of each
arm's own chain, and how much of it is the `_` arm's branches (one per
level) was not measured. Wide number, character and text matches go
through the literal case trees, which have a default branch, so they
should not show this; not measured.

## Options

1. **Skip checking the `_` arm's branches in a probe** (recommended). In
   `check_case_tree` (`lib.rs:8900`), while a probe is wanted
   (`decl.arm_probe.wanted`), a branch whose subtree is the leaf of the
   other probe (the `%equation-probe` at the synthetic `_` arm's span)
   gets a placeholder method without `enter_branch`. The term is discarded
   (`probe_row_in`: `r.map(|_| Some(()))`), and the wanted probe is in
   another branch. Removes the 77%.
2. **Also make the probe's compile linear** (a default branch for the
   `_` row instead of a copy per constructor). The remaining 17%, still
   quadratic but about 0.25 µs a branch (40 ms at 400 arms). Needs a
   constructor `Tree::Case` with a shared default, which the checker does
   not have. Not worth it unless stage 1's numbers say so.
3. **One probe for all arms** (compile the n-arm match once with a probe
   per arm). Linear, but it gives each arm the context the definition's
   tree gives it, refined by earlier arms, which is exactly what the solo
   probe avoids. Same result only when the arms' head constructors are
   distinct and none is a catch-all. Two code paths, and a condition to
   get right: not recommended.
4. **Read the shape off the pattern without elaborating.** Exact only for
   the simplest patterns; binder names and index refinement make it a
   second implementation of the checker. Not recommended.
5. **Cache or pass along the definition's tree** (the brief's question).
   Not applicable: nothing compiles the same match twice.

## Exactness of option 1

Same statements, proofs, hashes and messages, provided the implementer
confirms these (each is a short read; none was traced to the end here):

- **A branch whose check fails makes the probe fail today**, and the
  equation is skipped ("its patterns couldn't be read"). If a skipped
  branch could have failed, an equation would appear that did not before
  (new names, changed hashes). For a type with no indices, `enter_branch`
  on a variable has nothing to unify; restrict the skip to
  `data.indices().is_empty()` and to scrutinees whose type is such a
  type, unless the read shows indexed families are safe too.
- **Side effects of the skipped branches:** `arm_reach` (read by
  `warn_unreached` in `in_tree`), `LeafLog`, `branch_errors` and
  `lambda_warnings` (both truncated after the probe), metas (cleared).
  The skipped leaf is the `_` arm's, so the wanted arm's reach is
  unaffected, but check what `warn_unreached` does with an arm that no
  branch reached: the `_` arm must not become "unreachable" where it was
  reached before, even though probe warnings are dropped.
- **Steps fall** (17n² fewer per definition), so a definition near a step
  budget behaves differently. That is the D3447 kind of change
  (counts only), the orchestrator's call, with a performance-log entry.

## Plan

| Stage | Work | Model | Agent time |
|---|---|---|---|
| 1 | Option 1, with the restrictions above. Guard test beside `derive_cost::a_match_resolves_each_arm_once`: the equations' steps for `which` at 200 arms are at most 2.5 times 100's (today 3.9). Check: the equations example kinds, `hash_stability` snapshots unchanged, and nodes and skip counts for the probes above identical; measure 100/200/400 before and after; performance-log entry. Prediction: 400 arms 259 ms to 55-65 ms, steps 2.74 M to under 50 K | Opus (it is the match checker) | 25 min |
| 2 | Only if stage 1 leaves wide matches slow in something real: option 2 | Opus | 45 min |

Also worth a line on the tickets: correct SW-7340's title and the
SW-7331 log entry's "the match is compiled three times" (it is compiled
once, and each arm's equation probe compiles a two-arm match).

Derived instances (`==`, `<` on a 400-constructor type, SW-7323) do not
go through this: only definitions get `(equations)` rows. So this does
not move the 400 × 3 deriving probe.

## Not done

- No build, so nothing here was tried: the 75% is from the profile's
  shares, not a measurement of the change.
- The share of the `_` branches in deep-pattern probes (`fin-table-deep`)
  and in multi-column or nested matches.
- `tools/fmt` and AoC namespaces were not measured (a whole-namespace
  check is outside a lane's budget).
- The other callers of `probe_row` (`equations.rs:3993`, `4870`, `5025`:
  refined rows and lifted-match helpers) use the same probe and gain the
  same way; not counted separately.
