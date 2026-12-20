# SW-7400 review: trmc for mutual builders and branch fields

Opus review of `lane/SW-7400` (commit 9b12856ac4), 20 Dec 2026.

## Verdict

**Merge.** It found no wrong list, no wrong order of output, and no stack
regression. Mutual groups of 2 and 4 members, a restart through a helper,
a match in a field, and builders restarting each other over a literal all
give the same results as main's binary and the reference evaluator, on the
machine and natively. At 4M elements they run in constant stack where
main's machine runs out of frames. A group of 5 falls back as designed.

One behaviour change is new, and it shows only in a program that reaches
an open goal (`?`). It is the same class as two behaviours main already
has for tail-position calls, so it doesn't block. File it as one ticket
covering all three (Finding 1).

The +0.4% instruction count the lane saw isn't real. It comes from the
build, not from this change (Q4).

## Q1. Moving the hole field after the later fields

**What counts as plain.** `opt::trivial` admits `Local`, `Captured`,
`Global`, `Erased`, `Lit`, `DoneK` and a nullary constructor. None of these
performs an effect or divides. A `Local` read moves earlier, but `reuse`,
`slots` and `borrow` all run after `trmc`, so ownership is worked out from
the new order. A later field that isn't plain can't slip through. Probe
`b_later_nontrivial` (later field `k / 0 + k % 0`) is refused: its IR has
no `[cells]`, and the probe runs.

**The exception is `Global` of a constant.** Reading one computes the
constant on first use (`machine.rs`: "Constants are computed when first
used"). An open goal's constant reaches `?`. So in this function:

```
def mk2 (n: Nat) (k: Nat): T := match n with
  | 0 => Lf
  | Succ m => Nd (let k2 := k + 1; match m with
    | 0 => goalT
    | Succ j => mk2 m k2) goalB
```

the two binaries reach different goals:

| Run | Goal reached |
|---|---|
| reference evaluator | `goalT` |
| main's binary, machine and native | `goalT` |
| lane's binary, machine and native | `goalB` |

The twin builds `Nd(erased, Probe.goalB)` before it recurses.

The plain-call form `Nd (mk3 m (k + 1)) goalB` already does this on main:
main reports `goalB` and the reference evaluator `goalT`. So the lane
extends an existing reordering; it doesn't introduce the kind. It is
observable only when a run reaches `?`. Pure code has no other abort that
a plain field could trigger: `Nat` division by zero is 0, and effects are
heap values that this code doesn't perform.

**The walk.**
- `holds` covers `Let` (a call as the value, or a body that holds),
  `Match`, `NumSwitch` and `If` (any arm that holds), and a nested `Ctor`.
- Arms that don't call fill the cell with their value (`Zero =>
  %HoleFill(v4, v5, Lf)`).
- An arm ending in a non-member call is recorded as a leaf call, and the
  `reaches` check refuses the group if that call can come back. An arm
  ending in `Apply` or an effect native refuses it too.
- A call in a non-tail position (a scrutinee, an `if` condition, a field
  used some other way) is left in place, and the final "no call left that
  isn't a turn" check refuses the function.
- Nested lets work (probe `a_match_hole`: `let`, then `match`, then `if`,
  with a call in both branches).

So it is all-or-nothing, as before.

**The trivial check covers only the level where the branch sits.** In
`Pair (Cons x (match … build …)) heavy`, the outer hole is a `Ctor`, so
`heavy` is not checked and is evaluated before the inner match. This is
the same reordering as main's `Pair (build m) heavy`, so it is no new
class. A consistent rule would require plain later fields for every hole,
call holes included. That belongs to the ticket in Finding 1.

**A dropped `let` now reaches fields too.** In `Nd (let r := mk m (k + 1);
if m == 3 then Lf else r) k`, the branch that doesn't read `r` drops the
call. When the dropped recursion would have reached `?`:

| Run | Result |
|---|---|
| reference evaluator | aborts at `goalT` |
| main's binary | aborts at `goalT` |
| lane's binary | prints `3` |

Main does the same today for the tail-position form `let r := mk m (k +
1); if m == 3 then Lf else Nd r k`: it prints `2` where the reference
evaluator aborts. This is part of Finding 1.

## Q2. Groups

- **Discovery.** It uses Tarjan's algorithm, iterative, over `Graph::uses`
  (calls, partial applications and references, through lambdas). Each
  component is sorted, and a component larger than `MAX_GROUP` gets no
  group. The result doesn't depend on the order of the `uses` lists, and
  two dumps of `h_group4`'s whole IR were byte-identical.
- **Cap.** Groups of 2 and 4 are twinned (`b0[cells]` turns to
  `b1[cells]`, and so on). A ring of 5 falls back to single builds: lane
  and main both run out of frames on the machine at 4M, and natively they
  agree.
- **When the group fails.** The `i` alone build is tried. Later members
  retry the group only if `i` wasn't done, which can repeat a failing
  build up to 4 times. That costs some work but gives the same result each
  time, since member order comes from the sorted group.
- **Wrappers.** Each root gets its own wrapper, `wrapper(member.params,
  first + n)`, with its own parameter count. Twins take `params + 2`
  parameters (the cell and the index), and turns pass the callee's
  arguments unchanged. In probe `i_mixed`, `p (n, k)` and `q (k, extra,
  n)` have different arities and argument orders, and an `append` helper
  sits in the group. Its results agree with main, natively and on the
  machine.
- **Called from outside, or as a closure.** These calls go through the
  wrapper: `let f := b1`, then `f 5 1` from `main`, and `[3, 4].map (x =>
  (b0 x 1).sum)` all agree. A member used inside the group in a non-turn
  way (`[(r m k).length, ..r m (k + 2)]`) leaves its call in the twin, so
  the group is refused and each member is tried alone. That is what the
  lane's `ping`/`pong` test checks.
- **`[reuse]` and `[handled]`.** `reuse::apply` runs after `trmc`, so the
  `[reuse]` variants come from twins and `trmc` never sees one.
  `[handled]` twins aren't excluded by `is_twin`, which matches only
  `[direct]`, but that was already the case before this change. The native
  `handler_direct` tests pass.
- **Names.** Roots are `name[cells]`. Helper copies are `name[cells#N]`,
  with N the next global number. Both are deterministic for a given
  program. These are IR names only, so no kernel hash is involved.
- **The `leaf_calls` check** now checks every root rather than only
  `members[0]`, which is right for a group.

## Q3. `builds_around` and `restarts`

- **Bounded.** `calls_back` is a breadth-first walk of at most
  `MAX_GROUP - 1` = 3 levels with a `seen` set, over the tail calls only
  (`tail_calls`). A global that is being simplified counts as calling
  back, which refuses more unrolling, the safe direction.
- **Scope.** A call of another function is refused only when all three of
  these hold:
  - that function calls this one back within 3 calls;
  - this function's body has a tail call to it;
  - `builds_around` holds, with group calls counted only in a field or in
    tail position.
- **Compile-time cost.** I didn't measure it. Each check of an unrolling
  candidate can walk a few levels of bodies.
- **Scan.** Scan's `List.find` unrolling is untouched. The whole-program
  IR dump of `Aoc.Year2024.Day03.main` from the lane's binary and from
  main's binary is byte-identical, 6,040 lines. Copies
  `Std.List.find[Ops][Total][handled][12]` and `[13]` are present in both.

## Q4. Instruction counts

`bench/compare/instructions.py --runs 3 scan expressions`, median, in
instructions:

| Binary | scan | expressions |
|---|---|---|
| lane, the lane's own release build | 29.79 G | 44.39 G |
| main, `task build:base` | 30.33 G | 45.35 G |
| lane again | 29.82 G | 44.39 G |
| lane binary with main's runtime library | 29.85 G | 45.03 G |
| main's binary with the lane's runtime library | 30.35 G | 45.25 G |

Against this baseline the lane's binary is about 2% lower, not 0.4%
higher. The IR is byte-identical, and the counts follow which binary is
used, not the IR. So the difference is build-to-build: the two binaries
were built differently (kache in the worktree, a plain local build for the
baseline). It is not an effect of this change.

Two side observations:
- The two native executables differ in their runtime symbols: 3,317 against
  3,502.
- Two native builds of the same program from the same binary differ in
  about 23k bytes. The ad-hoc code signature would account for that.

Neither bears on the verdict. Comparing two builds this way is unreliable
at the level of 1 to 2%.

## Evidence

**Tests.** All were run one at a time, with `STITCHWORT_TEST_THREADS=2
NEXTEST_TEST_THREADS=2 nice -n 19`:

| Tests | Result |
|---|---|
| rt `it` without the heavy sweeps | 174 passed |
| rt lib | 87 passed |
| native `it` without `examples_agree` and `aoc` | 132 passed |
| cli `running`, `copy_model` and `run::` | 55 passed |

**Probes.** They are in the scratch folder `SW-7400r/probes`. Each ran on
the lane's binary and main's (`build:base`), on the machine and natively,
and the small ones on the reference evaluator too.

| Probe | What it checks | Result |
|---|---|---|
| `a_match_hole`, `a2_match_hole_4m` | a field that is a `let`, `match` and `if`, with an arm that doesn't call | agrees with main; 4M deep on the lane's machine, where main's machine runs out of frames |
| `b_later_nontrivial` | a later field that divides by zero | refused, runs |
| `d_goal_order` | Finding 1, the new case | lane reports a different goal |
| `e_goal_order_call` | Finding 1, as on main | main and lane both differ from the reference |
| `f_dropped_let` | Finding 1, the new case | lane prints `3`, main and the reference abort |
| `g_dropped_let_top` | Finding 1, as on main | main and lane both differ from the reference |
| `h_group2`, `h_group4`, `h_group5` | mutual groups of 2, 4 and 5, 4M elements, one member called from outside and as a closure | agree; 2 and 4 loop on the machine; 5 falls back |
| `i_mixed` | arities, argument order, a helper in the group, a group refused | agrees |
| `j_mutual_literal`, `j_mutual_literal_small` | the lane's `MUTUAL_BUILDERS` at 4M elements and at 300 | agree with main natively and with the reference at 300 |

## Findings to file

1. **`trmc` changes which `?` a run reaches, or whether it reaches one.**
   It reads later fields, including constants, before the recursion. It
   drops a `let` of a member call in the branches that don't read it,
   which skips the recursion there. Main does both for tail-position and
   plain-call holes, and SW-7400 extends both to fields that are a `let`,
   `match` or `if`. They show only when a run reaches `?`. Repros:
   - probes `d` and `e` for the order;
   - probes `f` and `g` for the dropped call.

   Possible fixes:
   - for the order, require plain later fields for every hole, and leave
     `Global` of a constant out of "plain" there;
   - for the dropped call, keep the `let` when a goal may be reachable.

   For Matt or the orchestrator to weigh, since it is a run-time semantics
   question about programs with open goals.
2. **(minor)** When a group fails, each of its members retries building
   it. Skipping groups already tried would avoid the repeated work.
3. **(process)** Instruction-count comparisons between a kache build and a
   `build:base` build differ by about 2% with identical IR (Q4). Comparing
   two `build:base` builds, one per commit, would give a fair baseline.
