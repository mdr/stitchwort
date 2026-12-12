# The constraint solver over arrays

**Status:** design, 11 Dec 2026 (SW-6614, Opus paper lane). Matt decided the end state in
D4051: rewrite `Aoc.Common`'s constraint solver over arrays, with an undo trail for search,
and redo its proofs; the interim tweaks (SW-6600, SW-6610) are dropped. Matt answered D4053
and D4054 yes (12 Dec). Fable's statement review is
[SW-6614-array-solver-statements.md](../reviews/SW-6614-array-solver-statements.md); its pins
P1-P9 bind the stages. Stage S1 is built (SW-6615; "S1 as built" in §9).
Inputs: [SW-6601's measurements](../reviews/SW-6601-solver-speed.md) and its prototypes
(`dev/prototypes/SW-6601-solver/`), the solver `aoc/src/Aoc/Common/Constraints.sw` (556
lines) and its proofs, read at `592f49d4b`. Labels: **[measured]** in SW-6601, user CPU,
native, median of 3; **[estimated]** my reckoning.

## 1. Summary

- **Day code doesn't change shape.** `ConstraintProblem v d` stays in the problem's terms:
  variables are `Position`s, `LightId`s or `LocationName`s, values are shapes or places, and
  solutions are `Map v d`. The solver numbers the variables itself, once, through a
  `Graph.Index v`; a grid day may pass `grid.index` so a variable's number is arithmetic.
- **Inside, everything is an array**: domains, propagators (numbered in run order), wake
  lists. The agenda keeps "what changed" only for propagators that read it (O3).
- **Search mutates one store in place and undoes from a trail** on backtracking. The proofs
  never see the trail: they are stated for a reference search that copies, and one theorem
  says the trail search returns the same.
- **Every top theorem keeps its statement word for word** (§5). Seven proof stages, about
  5-6 h of agent time by past actuals.
- **Targets** [measured on the prototypes]: part 1 3.71 s → ≤ 1.1 s; part 2 (pockets)
  28.7 s → ≤ 3.5 s; the reading-order search 16.9 s → ≤ 6 s [estimated], at no more than
  today's 145 MB.

## 2. The API day code writes

**Recommendation: keep it in the problem's terms; the solver numbers variables.**

The users are four: 2026 day 9 (`Position → Shape`, 19,028 variables), day 7
(`LocationName → Place`, unbounded values, linear equations), day 6's solver test
(`LightId → Position`) and `Aoc.Common.Tests.Constraints` (`Nat`, `Position`). Asking days
to number would put `row * width + column` and its inverse into every day, turn solutions
into `Map Nat d`, and lose the readable `Conflict position _ =>` messages. SW-6601 measured
what numbering buys by itself: **1.04x** on part 1 (O1) [measured]. The large gains come from
arrays and fewer lookups, not from `Nat` keys.

What stays the same: `ConstraintProblem { variables, values, constraints }`, `Values`
(`Among | Unrestricted`), `Constraint { scope, holds, propagators }` with its constructors
(`link`, `is`, `different`, `allDifferent`, `equation`, `linear`, `linearSystem`,
`checkOnly`), `Propagator.forward/full/byNeighbours`, `Pruning v d`, `deduce`,
`solutions`, `solutionsUpTo`, `only`, `Inference`, `Completeness`, `Uniqueness`.

What changes:

- **Numbering.** `problem.compile` builds a `Graph.Index v` from `variables` (a `Map v Nat`
  and an `Array v`, once), unless the problem names one: `{ …, index = grid.index }`, which
  numbers positions by arithmetic (`boxIndex`, `Aoc/Common/GridGraph.sw:120`). A given index
  that misses a variable is replaced by the built one (checked once at compile), so no
  theorem gets a condition on the index.
- **Propagators read the store by name**, as now (`store.candidates first`); a read is one
  `index.number` plus an array read, instead of today's three or four tree lookups. Their
  prunings name variables, as now. Custom propagators in days (Spike09's `noEarlyLoop`,
  `Tests/Constraints.sw`'s `partlyBounded`) keep their bodies but wrap them in `Whole` or
  `OfChanged` (below).
- **The `index` field** is `index: Graph.Index v := Graph.Index.none`, so every
  `ConstraintProblem` literal that doesn't name one still checks; the empty index misses every
  variable, so such a problem gets the built one.
- **O3 by type.** `Propagator.narrow` becomes a choice:
  `| Whole (Store v d → List (Pruning v d))` or
  `| OfChanged (Store v d → Set v → List (Pruning v d))`. Only `allDifferent` among the
  built-ins (and `noEarlyLoop`) reads what changed; the agenda keeps a changed set only for
  `OfChanged` ones. A type rather than a flag means a propagator can't claim one thing and
  do another.
- **Branching order** (D4054): search picks the unsettled variable with the fewest
  candidates, as now, or follows a given order: `problem.solutionsUpTo 1 (branchOn :=
  InOrder board.readingOrder)`. Spike09 had to copy the whole search out of `Aoc.Common` to
  get reading order, the strategy it measured (`runReadingOrder`, 16.9 s). Soundness and
  completeness don't depend on the order, since the solver still branches only on unsettled
  pending variables.
- **`Domain` and `Excluding` go** (internal; no day uses them). `Excluding` kept a variable
  with 1,681 values cheap while few were ruled out. With declared values read into the store
  once (O2), every variable starts at its declared `Set`, shared, not copied; a removal
  path-copies O(log n) nodes. That loses nothing and removes about a fifth of the store's
  proofs (`removeAmong`, `goneDomain` and their kin).

## 3. Store and agenda

```
Store v d = { index: Graph.Index v, cells: Array (Cell d), unbounded: Nat, size: Nat,
              trail: List (Nat, Cell d) }
Cell d    = | Absent | Open | Within (candidates: Set d)
```

`Absent` is a number that isn't a variable (an obstructed tile under `grid.index`); `Open` a
variable with no finite candidates yet (`Unrestricted`); `Within` the rest, starting at the
declared values (O2). **`Store.WellFormed`** becomes: `cells.size = index.size`; a cell is
`Absent` exactly when its number is no variable's; and `Counted` (`unbounded`, `size` are
the counts of `Open` cells and of candidates), which is `StoreCounts`' invariant today.
`withinDeclared` and `excludingDeclared` disappear: the declared values are the starting
store, and search's `NarrowedTo` already says a store allows nothing its start didn't.

**Bit masks (O6): no.** 9% over the array store [measured], and they lose `Unrestricted` and
tie `d` to a declared list's order. They can come back later as a second `Cell` form if a
day needs it; nothing in this design blocks that.

**Network.** Propagators in an `Array (Entry v d)` numbered in run order (scope length,
then place, as today's `(Nat, Nat)` keys), so a key is one `Nat` and `Pair.compareWith`
(8% of part 1 [measured]) goes. Wake lists in an `Array (List Watcher)` by variable number,
`Watcher = { key: Nat, wake: Wake }`. **Agenda** `{ queue: Set Nat, changed: Map Nat (Set
v) }`, the prototype's, with `changed` entries only for `OfChanged` keys. A bucket queue or
bit set for `queue` is the implementer's call after profiling. `propagate` keeps its
`decreasing (unbounded, size, queue.size)`.

**Failure path (P5).** The functions that run return the store when they fail, since search
must undo what it no longer has otherwise, and `applyAll` has written the earlier prunings of
a list when a later one fails: `Store.step` gives `(Store, Narrowing)` (`Unchanged`,
`Narrowed`, `Emptied`), `applyAllKeeping` gives `(Store, Result (List v) v)` and
`propagateKeeping` gives the store with an `Option (v, Nat)` failure. A pruning that would
empty its variable writes nothing. The names the statements use keep their types as
projections of those: `Store.apply: … → Option (Store v d)`, `Store.applyAll: … → Result
(Store v d, List v) v` and `Network.propagate: … → Result (Store v d) (v, Nat)`, so
`Propagator.Lawful`, `deduceRan` and `linearSystemFree` keep their text. An unchanged pruning
pushes nothing on the trail and returns the store it was given, as today's `narrowTo` does.

## 4. Search

**Recommendation: an undo trail, in the solver's code; proofs through a copying reference.**

The measurement: SW-6601's array search copied the store at each of about 950 branches,
19,600 cells each, and peaked at **392 MB** against today's **145 MB** [measured]; it still
ran 2.35x faster than today, against 2.9x on part 1 without search. Three ways out:

| | Branch cost | Read cost | Proof cost |
|---|---|---|---|
| Copy the array per branch | O(n) | O(1) | the reference itself |
| Persistent tree (today's `Map`) | O(log n) | O(log n), compares | today's |
| **Trail**: record each change, undo to a mark | O(changes) | O(1) | one equivalence theorem |

**How the trail lives in a pure language.** The semantics stay pure: `Array.set` returns a
new array, and the runtime does it in place when nothing else holds the old one. Search
threads one store through the branches linearly: at a node it reads the chosen variable's
candidates into a `List d` first (an immutable `Set`, so holding it shares no array), then
for each value takes `mark := trail.length`, applies `Keep chosen {value}`, propagates
(every write pushes `(number, old cell)` and the counters are saved at the mark), recurses,
and calls `undoTo mark`, which writes the old cells back and pops them. The fold carries
the store as its accumulator, never in a closure; the leaf builds its `Map` before the
store moves on. The implementer checks with the runtime's copy count (`stitchwort run
--machine`), aiming at zero copies in search; SW-6608's unexplained copy (an array in a
record in a tail loop) may bite here, so stage 1 runs that check.

`deduce` uses the same `apply`, recording into a trail it drops: at most one entry per
narrowing (≤ 78,476 on part 1), so one code path and one set of lemmas.

**Proofs.** `Proofs` defines `searchCopy`, the plain recursive search over the new store
(today's `search`, with the order option). It is never run. Every search theorem is proved
for it, porting `Search.sw` nearly line for line. One theorem then says
`(problem.searchTrail …).found = (problem.searchCopy …).found` and the store comes back
equal, resting on `undoTo mark (store after recorded sets) = store at mark` (by `Array.ext`,
`Array.getSet`, `Array.getSetOther`, all in std). The hard invariant (the trail since the
mark records exactly the overwritten cells) is in one place.

**A persistent native array instead?** Under `--js` std's `Array` is already a version
array (Baker's): older versions rebuild from a change log, which is a trail kept by the
runtime. If `--native` did the same, the solver could run `searchCopy` itself and drop the
trail and its theorem. That's a runtime design with a cost on every array program, and
unmeasured; the reference-search split keeps the switch cheap if it ever lands (the run-time
search becomes the reference one). Not proposed here; worth a measurement ticket.

**Search as an ability handler: no.** A `Choose` handler that resumes once per value would
hold the continuation, and with it the store, across resumptions, so the store is shared and
every `set` copies, which is exactly the cost the trail removes. A handler that threads the
store as state with undo is the trail again, behind more machinery. `solutions` stays a
function; a lazy stream of solutions is a separate question (streams, D3770-D3772).

## 5. Proofs

Today's solver proofs are 4,028 lines: `Proofs/Constraints.sw` 631 (store, `Admits`,
`WellFormed`, `apply`), `StoreCounts` 398, `Settling` 208, `Propagation` 794,
`PropagatorLaws` 566, `Search` 1,431, plus `Linear.sw`'s propagator part (about 100 of its
899) and day 7's `Correct.sw` (668, using `deduce*` and `Store.settledValue`).

**Top theorems, verbatim; each keeps its statement in the new solver** (the types it names
keep their names and meaning; `problem.Lawful` and `Solution` keep their definitions):

```
deduceForced (problem) (known a) (x) (value) (lawful: problem.Lawful)
    (deduced: problem.deduce = Deduced known) (solution: problem.Solution a)
    (settled: known.get x = Some value): a.get x = Some value
deduceConflict (problem) (x) (place) (a) (lawful: problem.Lawful)
    (conflict: problem.deduce = Conflict x place): ¬problem.Solution a
deducedVariables (problem) (known) (deduced: problem.deduce = Deduced known) (x) (value)
    (got: known.get x = Some value): x ∈ problem.variables
searchFromSound (problem) (limit) (a) (found: a ∈ problem.searchFrom limit |> Completeness.found):
    problem.Solution a
solutionsDistinct (problem): (problem.solutions |> Completeness.found).Distinct
solutionsUpToTake (problem) (n): (problem.solutionsUpTo n |> Completeness.found)
    = (problem.solutions |> Completeness.found).take n
solutionsComplete (problem) (all) (a) (lawful: problem.Lawful)
    (finished: problem.solutions = Complete all) (solution: problem.Solution a): a ∈ all
solutionsUpToComplete (problem) (n) (found) (a) (lawful: problem.Lawful)
    (finished: problem.solutionsUpTo n = Complete found) (room: found.length < n)
    (solution: problem.Solution a): a ∈ found
onlyOne (problem) (s) (lawful: problem.Lawful) (one: problem.only = Complete (OneSolution s)):
    problem.Solution s ∧ ∀ (t: Assignment v d) => problem.Solution t → t = s
onlySeveral (problem) (s t) (two: problem.only = Complete (SeveralSolutions s t)):
    problem.Solution s ∧ problem.Solution t ∧ s ≠ t
onlyNone (problem) (a) (lawful: problem.Lawful) (none: problem.only = Complete NoSolution):
    ¬problem.Solution a
onlyUnbounded (problem) (variables) (found) (unbounded: problem.only = Unbounded variables found):
    found.length ≤ 1 ∧ ∀ (s: Assignment v d) => s ∈ found → problem.Solution s
```

(all prefixed `ConstraintProblem.`, with `[auto ordV: Ord v] [auto ordD: Ord d]`), plus every
constructor's `…IsLawful`/`…Lawful` and `…NeedsScope` in `PropagatorLaws` and
`Constraint.linearSystemLawful`/`linearLawful` in `Linear.sw`, statements unchanged. With a
branching order, the search theorems hold for every order: `solutionsComplete` gains no
hypothesis, and `solutionsUpTo`'s take-theorem compares against `solutions` with the same
order. `Propagator.Lawful` keeps its text, but not quite its meaning: it quantifies over
well-formed stores, and the new `WellFormed` adds `Counted` and the index's shape, so it
quantifies over fewer stores and asks a little less of a propagator. That is safe: the top
theorems take `lawful` as a hypothesis, so they get slightly stronger, and the constructors'
`…Lawful` theorems, formally weaker, are only ever used as that hypothesis. The cost is on
the other side: every store a propagator runs on must be proved `WellFormed` in the new sense,
from `problem.store` on, with no new hypothesis on a top theorem (P2). With `narrow` a choice
its body reads `p.run store changed` where it read `p.narrow store changed` (the `Whole` form
ignores `changed`), so it still quantifies over whatever the propagator is told changed.

The internal theorems (`propagateKeeps`, `deduceRuns`, `deduceRan`, `propagateSettled`,
`storeWellFormed`) are restated over the new `Store`/`Network`/`Agenda` with the same
conclusions; they aren't top theorems, but the orchestrator checks each keeps its meaning
(D2436).

| File | Fate | Why |
|---|---|---|
| `Proofs/Constraints.sw` (631) | rewritten, ~400 | array cells; no `Excluding` |
| `StoreCounts` (398) | rewritten, ~250 | counters over `Cell`s |
| `Settling` (208) | carries over, edits | stated through `count`/`value` |
| `PropagatorLaws` (566) | carries over | through read lemmas (`memOfGet`, `valueGet`); `allDifferent` takes `OfChanged` |
| `Linear.sw` store part (~100) | carries over, edits | same |
| `Propagation` (794) | half each | `propagateKeeps`' induction stays; network, watchers, agenda lemmas redone for arrays and O3 |
| `Search` (1,431) | carries over to `searchCopy` | same recursion, plus the order |
| new: trail equivalence | ~300 [estimated] | §4 |
| day 7 `Correct.sw` | real edits | `locationsSolution` unfolds `problem.store` and computes `allows`; three sites use `deduceRan`'s `s.variables = problem.store.variables`; one uses `Store.settledValue` and `settledGetOf`. P1's `solutionIff` and P6's `Store.Has` remove most of it |

## 6. Grid

**Not part of this work; do SW-6594 first or beside it.** O(1) grid reads gave part 1 about
1.08x [estimated by difference], and day 9's candidate shapes are read once at compile now
(O2), so the solver's speed doesn't hang on the grid. SW-6594 (cache height and width in
`Grid`) plus a one-line `Grid.index` (`boxIndex grid.height grid.width`) is what the solver
wants from it; day 9 can read cells through the existing `grid.lookup` (O(1) table).
Rows as arrays inside `Grid` is a wider change, with 78 files and the `Grid`/`GridCells`
proofs (695 lines), and its own ticket if wanted.

## 7. Targets and the benchmark

Day 9's input, native, user CPU, median of 3:

| Benchmark | Today | Target | Basis |
|---|---|---|---|
| P1, `solvePart1` | 3.71 s, 111 MB | ≤ 1.1 s | O4+O3 1.05 s; with O(1) grid 0.73 s [measured] |
| PK, `main`'s `solvePart2` | 28.74 s, 136 MB | ≤ 3.5 s | O2+O3+O7 on the old store 3.53 s [measured] |
| RO, reading-order search | 16.86 s, 145 MB | ≤ 6 s, ≤ 145 MB | 7.16 s / 392 MB with copies [measured]; trail [estimated] |

A task, `bench:solver`, builds day 9 native and prints the three, best of 3, with peak
memory, and the performance log gets an entry per stage that moves them. RO needs Spike09's
`noEarlyLoop` and loop problem, which live only in the AoC session's
`/Users/Shared/sw-day09-spike/`; they should be committed (as a day 9 test or benchmark
program, the AoC session's call), else RO is measured from the prototype harness.

## 8. Migration

All users move in the last stage, with no compatibility layer: 2026 day 9 (`deduce`,
`solutions`), day 7 and `Day07/Proofs/Correct.sw`, day 6's `Tests/Solving.sw`, and
`Aoc.Common.Tests.Constraints`. While the proofs are redone, the new solver lives beside the
old one (`aoc/src/Aoc/Common/Solver/`, namespace `Aoc.Common.Solver`), so `aoc/` keeps
checking; the last stage deletes the old solver and proofs and moves the new names into
`Aoc.Common` (orchestrator's call).

## 9. Stages

Sizes from the solver-proof lanes of 7-8 Dec: steps 2 (store, Opus 16 min), 3
(propagation, Sonnet 15), 4 (propagator laws, Sonnet 30), 5 (linear, Opus 25) and 7 (search,
Opus 44); and SW-6601 (Opus 43). Estimates in agent time.

| # | Model | Est. | Delivers | Tests |
|---|---|---|---|---|
| S0 | Sonnet | 20 min | SW-6594: `Grid` caches height and width; `Grid.index`; lemmas kept | `Common.Tests` grid tests; check `Aoc.Common` |
| S1 | Opus | 60 min | `Aoc.Common.Solver`: the array store, `Cell`, compile with index, network, O3 agenda, `searchCopy` and the trail search, `branchOn`; the failure path (P5: the run-time functions return the store when they fail; the statement names are projections); ported `Common.Tests.Constraints`; P1/PK/RO measured on scratch copies; zero copies in search | the ported tests; P1, PK, RO answers and times |
| S2 | Opus | 45 min | store proofs: `WellFormed`, `Admits`, `apply`/`applyAll` keep both, counters, settling | check `Aoc.Common` proof files |
| S3 | Sonnet | 40 min | propagator laws for every constructor, `Linear.sw`'s part, and `Constraint.linearSystemFree` (`Proofs/LinearFree.sw`, P9: the completeness half of day 7) (after S2) | same |
| S4 | Opus | 60 min | propagation: network/watchers/agenda lemmas with O3, `propagateKeeps`, the `deduce` theorems (after S2, beside S3) | same |
| S5 | Opus | 60 min | search theorems on `searchCopy`, any order (after S4) | same |
| S6 | Opus | 60 min | trail search = `searchCopy`, store restored (after S1; beside S2-S5) | same |
| S7 | Sonnet | 45 min | switch: days 9, 7 (and its proofs), 6's test, `Common.Tests` move; old solver deleted; names into `Aoc.Common`; `bench:solver`; performance-log entry | check each moved day; `bench:solver` |

S6 is the hard invariant: an Opus lane that reports itself stuck there is rerun on Fable
(D3682). Statements are kept word for word, so the orchestrator checks them statement by
statement (D2436); a Fable review is needed only if one has to change.


### S1 as built (SW-6615, 12 Dec 2026)

`aoc/src/Aoc/Common/Solver/Solver.sw` (namespace `Aoc.Common.Solver`), tests in
`aoc/src/Aoc/Common/Tests/Solver.sw` (the 26 tests of `Tests/Constraints.sw`, same expected
results, plus 14 for orders, the reference search, indexes, `Among ∅` and repeated variables).
`Values`, `Pruning`, `Wake`, `Deduction`, `Inference`, `Completeness`, `Uniqueness` and
`Assignment` are `Aoc.Common`'s, unchanged.

**Measured** (day 9's input, native, user CPU, median of 3, answers checked; scratch copies of
`solvePart1`, `solvePart2` and Spike09's reading order on the new solver, the old ones as
built today):

| Benchmark | Old | New | Target |
|---|---|---|---|
| P1 | 3.75 s, 112 MB | **0.92 s**, 93 MB | ≤ 1.1 s |
| PK | 19.65 s, 136 MB | **1.90 s**, 117 MB | ≤ 3.5 s |
| RO | 16.61 s, 145 MB | **7.07 s**, 142 MB | ≤ 6 s, ≤ 145 MB |

Array copies (`run --machine --profile`): none in propagation or search, on RO's full input
and the tests' problems. RO misses its time target by about a second; its profile is
`noEarlyLoop`'s chain walks and the sets it builds (`Map.Tree.balance`/`insertWith` about 40%),
not the store, so it's the propagator's to win.

Where the code differs from the text above, all internal:

- **Marks are passed, not read.** `propagateKeeping` takes the store's mark as an argument and
  its `decreasing` is over that mark's counters, not the store's; `searchTrail` takes its
  store's mark too. Reading `store.unbounded` after the store has been passed on keeps the old
  store alive, and every write then copies the array (one copy per write before the change).
  S4 proves the mark equals `store.mark` where it's needed.
- **One match for a write.** `Store.step` reads and writes the cell under a single match on the
  store; `narrowTo` is gone (`Pruning.keeps` says what a pruning keeps of a cell). Reading
  `store.cells` in one function and writing in another held the array twice.
- **`pick` returns the candidates** and search's branch test is a `match present: … with`, not
  a dependent `if`: a read of `narrowed`, or an `if`'s arm closures, in `searchTrail` held the
  store across the fold.
- **Propagation stops on a counter that grows.** `propagateKeeping` recurses on the old store
  when a write left the counters unchanged-or-larger in today's code; here, equal counters
  recurse on the new store (nothing was written), and larger ones, which no write makes, stop
  with the store as it is. S4 proves that case unreachable (or that stopping keeps
  `propagateKeeps`).
- **Order below a node.** `InOrder` carries the rest of the order down: the variables after
  the one chosen, and before them the pending ones it skipped while `Open` (they may get
  candidates later). The pick is still P3's, since the variables dropped are settled or no
  longer pending, and stay so below.
- A runtime fix came with it: `rt/src/dead_params.rs` now also passes `Erased` for a
  closure's captures its lambda never reads, so a fold's callback in search doesn't hold the
  store (SW-6615; test `a_closure_capturing_an_array_only_to_pass_it_on_keeps_no_copy`).

### S2 as built (SW-6616, 12 Dec 2026)

`aoc/src/Aoc/Common/Solver/Proofs/` (namespace `Aoc.Common.Solver.Proofs`): `Store.sw` (one
pruning, many prunings, settling, propagation's marks) and `Problem.sw` (the starting store,
`Solution`). `Store.WellFormed` and `Store.Counted` live in `Solver.sw`, since another namespace
can't add a type to `Store`.

- **`Store.WellFormed`** is `sized` (`cells.size = index.size`), `numbered` (a cell other than
  `Absent` only at a number some `x` has) and `counted` (`Counted`: `unbounded` and `size` are
  `sumBy` over `cells.toList`). Which numbered values are the problem's variables is not a
  property of the store alone (under `grid.index` an obstructed tile is numbered but `Absent`), so
  it is `ConstraintProblem.storeHas`: `problem.store.Has x ↔ x ∈ problem.variables` (P6).
- **`Solution`** is defined as P1's right side, so `solutionIff` holds by definition;
  `solutionStoreIff` gives the old definition back (`store.Admits a ∧` the constraints).
  `Propagator.Lawful` is P2's text with `p.run`; `Store.Admits` reads `Has` where the old store
  read `variables`, and so does `Pruning.Permits`.
- **`storeWellFormed`** has no hypotheses; it rests on `indexOfCovers` (the built index numbers
  every listed variable) and S1's `numberInBelow`/`numberInRoundTrip`, through `numberingCovers`.
- **One step:** `Store.stepShape` is the one place `step`'s matches are replayed; `stepIndex`,
  `stepHas`, `stepAdmits` (no `WellFormed` needed), `stepWellFormed`, `stepOrder` (a step that
  writes is `Smaller`, one that doesn't returns the store), `stepKeepsSettled`,
  `stepKeepSettles`. `apply*` and `applyAllKeeping*` lift them; `Store.applyAllCounted` says a
  successful `applyAll` returns the store with nothing narrowed, or a `Smaller` one.
- **Marks (for S4):** `Network.propagateKeepingStep`: from `store.mark`, a propagator that
  succeeds hands on to `next.mark`, whichever branch runs, so the mark is always the store's and
  the "counters grew" stop is unreachable.
- Run-time change: the starting store's two fold callbacks became named functions
  (`ConstraintProblem.placeCell`, `Cell.tally`) so lemmas can name them. Same results; the
  copy count of eight queens under `run --machine --profile` is the same before and after (931,
  all in `Store.step`, so S1's "none in search" doesn't hold on that program: see SW-6616's
  report).

### S4 as built (SW-6618, 12 Dec 2026)

`aoc/src/Aoc/Common/Solver/Proofs/Propagation.sw` (same namespace). The three `deduce` top
theorems keep their text; `deduceRan` reads `p.run` for `p.narrow` and `∀ (y: v) => s.Has y ↔
problem.store.Has y` for `s.variables = problem.store.variables`, keeping `s.Counted` as its own
conjunct; `deduceRuns` ends `∀ (x: v) => next.Has x ↔ x ∈ problem.variables` (P6).
`Propagation.Network.propagateKeeps` takes the network's index as an argument and holds for every
index.

- **One induction shape.** Each proof runs along `propagateKeeping agenda store store.mark`;
  `Network.propagateKeepingStep` gives every successful propagator's step, and
  `Store.applyAllCounted` splits it into "narrowed nothing" (`propagateKeepingRestart`: the rest
  of the agenda on the same store) or `Smaller`, so the old four-way split on the counters is
  gone and the "counters grew" stop is never reached.
- **For S5:** `Network.propagateKeepingDone` (a propagation that ends well returns
  `(final, final.mark, None)`), `Network.propagateTrace` (keeps settled, well formed, same `Has`),
  `Network.propagateFrom` (keeps a solution), `ConstraintProblem.networkKeeps` (for any index).
- **Queueing (P6):** `Network.everythingQueues` and `ConstraintProblem.propagatorQueued`: an
  entry of the network is found from the problem's constraint through the sort (a permutation,
  `List.anyPerm` on the entry's place, then `List.allSortWith` for which entry is at that place).

### S5 as built (SW-6619, 12 Dec 2026)

`aoc/src/Aoc/Common/Solver/Proofs/Search.sw` (same namespace). Each search theorem is proved of
`searchCopy` for every order, carried to `searchFrom` by S6's `searchFromIsCopy`, and stated once
with the order quantified and no hypothesis on it (P3): `searchFromSoundBy`, `solutionsDistinctBy`,
`solutionsUpToTakeBy`, `solutionsCompleteBy`, `solutionsUpToCompleteBy`, `onlyOneBy`,
`onlySeveralBy`, `onlyNoneBy`, `onlyUnboundedBy` (order right after `problem`). The nine top
theorems without `By` are their instances at `FewestCandidates`, their text byte for byte the old
solver's.

- **What the order needs:** only `pickSome` (the pick is pending, has more than one candidate, and
  search tries its candidates) and `pickNone` (no pick means no pending variable has more than one).
  `fewestOf` names the fewest-candidates pick through `pick`'s own lifted `Store.pick.choices`, since
  a `match` on a copy written with another function doesn't find it in the hypothesis.
- **Narrowing** (`Store.NarrowedTo`: allows no new value) is proved here for a step, `applyAll` and
  propagation (`Network.propagateNarrows`, the induction of `propagateTrace`); the old store had it
  in `Search.sw` too.
- **"Settled off the pending set"** is now `Store.Settled` (count one), kept by S2's and S4's
  `KeepsSettled` lemmas; the old store's "`Within` domain allowing only `a`'s value" is gone.

### S7 as built (SW-6621, 12 Dec 2026)

The array solver is `Aoc.Common`'s solver: `aoc/src/Aoc/Common/Solver.sw` (namespace
`Aoc.Common`, with the types it shared with the old one: `Assignment`, `Values`, `Pruning`, `Wake`,
`Deduction`, `Inference`, `Completeness`, `Uniqueness`), its proofs in `aoc/src/Aoc/Common/Proofs/`
(`Store`, `Problem`, `Propagators`, `Propagation`, `Search`, the store half of `LinearFree`;
namespace `Aoc.Common.Proofs`) and `Proofs/Trail.sw` (`Aoc.Common.Proofs.Trail`); tests in
`Tests/Solver.sw`. Days import it from `Aoc.Common` as before. The old `Constraints.sw`, its
proofs (`Proofs/Constraints`, `StoreCounts`, `Settling`, `Propagation`, `PropagatorLaws`,
`Search`, and the store parts of `Linear`, `LinearComplete`, `LinearFree`) and
`Tests/Constraints.sw` are gone.

- **`NeedsScope` kept.** S3 ported the laws but not `Constraint.NeedsScope` and the
  constructors' `…NeedsScope` theorems; they read no store, so they moved to
  `Proofs/Propagators.sw` as they were, with `LinearEquation.holdsMissing` and the sum lemmas
  under it.
- **`Constraint.linearSystemRan`** (day 7's consistency half) is restated over the new store as S3
  restated `linearSystemFree`: `p.run` for `p.narrow`, `∀ (y ∈ scope) => s.Has y` for
  `scope ⊆ s.variables`. Not a top theorem.
- **Day 7** (F8): no statement changed. `locationsSolution` gives `Solution`'s three parts
  directly (an `Unrestricted` variable rules nothing out), and the `deduceRan` sites read
  `s.Has` through `ConstraintProblem.storeHas`.
- **Day 9** passes `index = board.grid.index`. Same answers, both parts.
- **Benchmark:** `task bench:solver` builds `Aoc.Year2026.Day09.Bench` (`part1`, `part2`,
  `readingOrder`, Spike09's whole-loop search with `noEarlyLoop`) natively and prints best of 3.
  Numbers in docs/performance/log.md (SW-6621).

## 10. Decisions for Matt

**D4053: day code keeps writing problems in its own terms (`Position`-keyed variables,
domain values, solutions as `Map Position Shape`), with the solver numbering variables
internally, optionally through a `Graph.Index` a day passes (`index = grid.index`)?**
[rec: yes. Numbering in days measured only 1.04x and would spread `row * width + column`
through every solver day.]

**D4054: search takes a branching order, `branchOn := InOrder variables`, besides today's
fewest-candidates default?** [rec: yes. Day 9's fast search was reading order, which today
needs a copy of the solver's search; every search theorem holds for any order.]
