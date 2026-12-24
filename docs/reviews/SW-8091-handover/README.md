# SW-8091 handover: why a `cases` split on a handler goal costs millions of steps

Written from the SW-8050 lane's final report (24 Dec 2026), for whoever takes
SW-8091. The measurement per phase it asks for is in
[measurements.md](measurements.md), which corrects the guess below.
The files beside this one were copied from that lane's scratch folder, which
may be cleared.

## The ticket

Each split on a goal that holds a whole handler costs 3 to 9 million steps of
the 20 million `cases` allows, so a rule about a handler can't be proved by
plain `cases`. First measure, on the lend proof (`way`, then the books test),
where one split's steps go: computing the goal again, reading it back, finding
what to split, abstracting the scrutinee, checking the motive, the closers
tried on each arm. Then say what would make a split cost what its arm holds and
not the whole handler, in order of likely gain. No fix is built in the first
round; raising the limit is not the answer unless the numbers say the work is
irreducible. A `cases` trace behind the usual trace flag is worth keeping if it
falls out of the measuring.

## Reproducers

| File here | Tree it needs | Theorem | Result |
|---|---|---|---|
| `ProbeD-at-c40034bd84.sw.txt` | std and the trial (`docs/reviews/library-loans`) as at commit c40034bd84; put it at `src/Village/ProbeD.sw` there | `lendKeepsOneLoanEach` | `E-CASES-BUDGET` at 20,000,000 steps, 3 splits |
| `ProbeC-current.sw.txt` | current std; a copy of the trial; `src/Village/ProbeC.sw` | `lendKeepsBooks` | `E-CASES-BUDGET`, 3 splits (`lend book reader today` taken apart as data, `o✝`, `rest✝ (Known library way)`) |
| `ProbeC-current.sw.txt`, `ProbeB-current.sw.txt` | current | `lendKeepsWritten`, `lendKeepsCases` | `E-CASES` after 2 and 1 splits |
| `ProbeA-current.sw.txt` | current | `returningShrinksCases` | `E-CASES` before SW-8050's closer; checked with the prototype build, not rerun on the final one |

Commands, from the trial's folder (a copy in scratch, never the one in the repo):

    STITCHWORT_JOBS=2 <binary> check --std-dir <tree>/crates/elab/src/std \
      --cache-dir <scratch>/cache --only Village.<theorem> Village

A cold run is 2 to 4 minutes of std; warm, 12 to 16 s. `check` in a project
takes namespaces, not files; `--only` picks the theorem.

## How steps were counted

- `instrumentation-against-b898985a52.patch.txt` is the SW-8050 prototype with
  its tracing (the closer itself is now on main's way in as SW-8050; only the
  tracing part is of use). With `SW8050=count` it prints to stderr one
  `SW8050 node … cases=N depth=D clock=C last=[…]` line per case, where `clock`
  is `cx.g().machine.budget.clock()`. A split's steps are the difference
  between consecutive node clocks. `summ.zsh.txt` summarises a trace.
- The node line sits just after the contradiction closer and has no per-phase
  clocks. Those are still to be added.
- Step totals per declaration: `check --timings=all --no-project-cache`
  (`steps.zsh.txt` sums them for a file). `STITCHWORT_STEP_PHASES=1` prints
  nothing by itself.

## Figures on `lendKeepsOneLoanEach`

| Clock at case | Split that follows | Steps to next case |
|---|---|---|
| 1,882,533 (first) | `way` | 7.2 million |
| 9,037,293 | books filter `isEmpty` | 9.2 million |
| 18,245,853 | readers filter `isEmpty` | 2.9 million |
| 21,179,411 | budget runs out | |

Four cases opened, none closed, none dead.

## The path of one split

In `crates/elab/src/cases.rs` unless noted:

1. `node` calls `node_closers`: `by_computation`, `by_contradiction`,
   `by_known_value`, `take_apart`, `by_hypothesis`, `by_hypothesis_part`,
   `by_parts`, `substitute`, `apply_guarded`.
2. `node_splits`: `false_number_equation`, `open_parts`, `or_hypothesis`, then
   `find_split` (the `Finder`: `survey_chain`, `walk`, `chain`; it reads values
   back with `read_back`, capped at 100,000 nodes).
3. `split_on` calls `split_match`: `too_large_to_split`, `quote_folded` of the
   atom, `atom_type`.
4. `matching::generalised_split` in `crates/elab/src/matching.rs`:
   `split_ready` (`one_scrutinee`, `generalised_read` for the occurrences,
   `generalised_bind` for the abstraction, motive and hypothesis copies), then
   `in_arms` (each arm re-enters `node` through the `Expr::Cases` body), then
   `split_leave`.

## The previous lane's guess (unmeasured)

- Most likely the goal is evaluated and read back whole several times per
  split: it holds the entire handler stuck on its first decision, and the
  closers, the `Finder` and `generalised_read`/`generalised_bind` each read it
  again.
- The `way` split costing 7 million with nothing yet decided suggests the cost
  follows the size of the handler, not the arm. The third split is cheaper
  (2.9 million), which fits the goal shrinking as decisions are fixed.
- Clocks around `find_split`, `generalised_read`, `generalised_bind` and the
  arm's first `by_computation` would be the first to add.

## A proper trace

`crates/elab/src/trace.rs` has `Switch::read` with `rewrite_on()` and
`rewrite_line()`; a `STITCHWORT_TRACE_CASES` would sit beside them, documented
in the table in `docs/testing.md`.
