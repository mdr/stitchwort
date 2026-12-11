# Review: statements in docs/proposals/array-solver.md (SW-6614)

Fable paper review, 11 Dec 2026. Read only; nothing built or checked by machine.
Compared against `aoc/src/Aoc/Common` at `main` (the solver is unchanged since `592f49d4b`,
the commit the note read). Paths below are relative to `aoc/src/Aoc/Common/` unless they
start with `docs/` or `aoc/`.

## Verdict

**Proceed with pins.** The twelve top theorems in §5 match today's text, and none has to
get weaker. But "word for word" is true only of the theorem text: every one of them means
what `Solution`, `Lawful`, `problem.store` and `Store.applyAll` mean, and the note changes
all four underneath. Nine pins (P1 to P9) keep the meaning fixed; P1, P3, P4 and P5 are the
ones where a stage could silently prove less. Two claims in the note are wrong and affect
stage scope (F8, F9).

## What matches

- The 12 top theorems (note lines 163-187) agree with the source, binder for binder, with
  types elided: `deduceForced` `Proofs/Propagation.sw:354`, `deduceConflict` `:367`,
  `deducedVariables` `:784`, `searchFromSound` `Proofs/Search.sw:551`, `solutionsDistinct`
  `:788`, `solutionsUpToTake` `:938`, `solutionsComplete` `:1292`, `solutionsUpToComplete`
  `:1304`, `onlyOne` `:1366`, `onlySeveral` `:1387`, `onlyNone` `:1404`, `onlyUnbounded`
  `:1419`. The lawful/no-lawful split is right: six take no `lawful`
  (`deducedVariables`, `searchFromSound`, `solutionsDistinct`, `solutionsUpToTake`,
  `onlySeveral`, `onlyUnbounded`).
- `…Lawful` / `…IsLawful` / `…NeedsScope` for every constructor exist as the note says
  (`Proofs/PropagatorLaws.sw:69-565`), and `linearSystemLawful`/`linearLawful`
  (`Proofs/Linear.sw:806`, `:814`).
- No solution set becomes "up to renaming": assignments stay `Map v d`, and `Graph.Index`
  carries `roundTrip` as a field (`crates/elab/src/std/Graph/Search.sw:350-358`), so a given
  index can't number two variables alike. The fallback for an index that misses a variable
  means no theorem needs a condition on the index. Good.
- Removing `Excluding` doesn't change what a problem may declare: `Values` (`Among |
  Unrestricted`) is untouched, and today no well-formed store has `Excluding` on an
  `Unrestricted` variable (`Constraints.sw:158`, `excludingDeclared` `:56`).
- "Any order" is a strengthening, not "some order", provided P3 holds.

## Findings

**F1. `Solution` "keeps its definition" but its meaning moves.**
`ConstraintProblem.Solution` is `problem.store.Admits a ∧ …` (`Proofs/Propagation.sw:20-23`),
and `Store.Admits` is stated with `store.variables` and `store.allows`
(`Proofs/Constraints.sw:11-13`). The new store has neither field; `problem.store` is built
through an index. Every top theorem's meaning is therefore whatever the new
`Admits`/`allows`/`problem.store` say. Nothing in the note fixes that. → P1.

**F2. `Propagator.Lawful` gets weaker, which is safe, but not "keeps its meaning".**
Lawful quantifies over well-formed stores (`Proofs/Propagation.sw:12-17`). The new
`WellFormed` adds `Counted` and the index shape (note line 85), so fewer stores, so
`p.Lawful` asks less of a propagator. Top theorems take `lawful` as a hypothesis, so they
get slightly stronger; the constructor `…Lawful` theorems get formally weaker but are only
ever used as that hypothesis. Acceptable; record it rather than claim "unchanged". The
danger is the other direction: every store a propagator is run on must then be proved
`WellFormed` in the new, stronger sense, from `problem.store` on, with no new hypothesis on
a top theorem. → P2.

**F3. With `branchOn`, the verbatim statements cover only the default order.**
`problem.solutions` in the twelve means the default. "The search theorems hold for every
order" (note line 194) needs statements that quantify over the order, which is new text.
Also the note never says what `InOrder vs` does when `vs` omits an unsettled variable,
repeats one, or names a non-variable. If search went to a leaf when the order ran out,
`leaf` returns `[]` for a store with an unsettled variable (`Constraints.sw:461`) and
search would answer `Complete []` with solutions left: `solutionsComplete` would be false.
→ P3.

**F4. The trail theorem as worded is too weak, and the failure path isn't designed.**
Note line 135: `searchTrail.found = searchCopy.found` and the store comes back equal.
(a) `.found` drops the `Unbounded` set; `solutionsComplete`, `solutionsUpToComplete` and
all four `only*` theorems case on `Complete` vs `Unbounded`, so they don't transfer.
(b) "equal" must be record equality (cells, counters, trail), not same reads: propagators
are arbitrary functions of the `Store`, so results agree only if the stores they are given
are identical.
(c) Today `Store.apply` returns `None`, `applyAll` returns `Err variable` and `propagate`
returns `Err (variable, constraint)` (`Constraints.sw:124`, `:162`, `:416`): the store is
gone on failure. A search that threads one store can't undo what it no longer has, and
`applyAll` has already written the earlier prunings of the list when a later one fails. So
the functions that run must return the store on failure too. That changes the type under
`Propagator.Lawful`'s body (`store.applyAll … = Ok (next, narrowed)`), `deduceRan`'s
conclusion and `linearSystemFree`'s hypothesis.
(d) `deduce` runs the recording `apply` too (note line 129), and six of the twelve have no
`lawful`, so the equivalence must be unconditional and cover `deduce`.
→ P4, P5.

**F5. `deduceRan` would be false with wake lists by variable number alone.**
Today `everything` folds over `network.watchers`, a `Map v …` holding every scope variable,
declared or not (`Constraints.sw:388-401`), so every propagator of a constraint with a
non-empty scope is queued. `deduceRan` (`Proofs/Propagation.sw:753-767`) has only
`x ∈ c.scope`, no `x ∈ problem.variables`. With wake lists in an array by variable number
(note line 97), a constraint whose scope variables have no number is never queued, and
`deduceRan` would need a new hypothesis. Day 7's `locateConsistent` and `locateAmbiguous`
(`aoc/src/Aoc/Year2026/Day07/Proofs/Correct.sw:426`, `:522`) rest on it. → P6.

**F6. Reads at a non-variable change.** Today `store.candidates x` for an undeclared `x`
answers from `problem.values x` (`Constraints.sw:99`, `None, Among all => Some all`). An
`Absent` or unnumbered cell has nothing to answer from. No theorem depends on it
(`NeedsScope` makes such constraints unsatisfiable, and `Store.memOfGet`,
`Proofs/PropagatorLaws.sw:26`, puts every assigned variable in the store), but pruning and
which `Conflict` is reported can differ. → P7.

**F7. Order of results and of conflicts isn't a theorem but is observable.** `solutionsUpTo
1`, `only`'s `SeveralSolutions s t` and `Conflict x place` depend on tie-breaks: today
`pending.toList` in `Ord v` order then `minBy` (`Constraints.sw:502`), candidates in `Set`
order, propagators by `(scope.length, place)`. Numbered pending sets would break ties by
number. → P8.

**F8. Day 7 is not "names only" (note line 215).** `locationsSolution` proves
`problem.store.Admits a` by unfolding the store and `byComputing` on `allows`
(`Correct.sw:259-262`); three sites use `deduceRan`'s `s.variables = problem.store.variables`
and `scope ⊆ s.variables` (`:446-449`, `:558-565`, `:605-609`); `:567-569` uses
`Store.settledValue` and `settledGetOf`. All need real edits once `problem.store` goes
through an index. S7's 45 min for Sonnet is light; P1's lemma removes most of it.

**F9. `Constraint.linearSystemFree` is missing from the note.**
`Proofs/LinearFree.sw:372-382` is stated over `s.applyAll (p.narrow s changed) = Ok …`,
`Store.WellFormed`, `s.Counted` and `scope ⊆ s.variables`, and its proof builds
`s.applyAll [Keep y Set.empty] = Err y` (`:409`). It is the completeness half of day 7 and
belongs in S3 with a pinned statement. → P9.

**F10 (small).** "Custom propagators keep their code" (note line 55) contradicts `narrow`
becoming `Whole | OfChanged` (line 57): `Tests/Constraints.sw:207` and `noEarlyLoop` write
`narrow = store _ => …` and must wrap it. And `{ …, index = grid.index }` adds a field to
`ConstraintProblem`: every literal (`Tests/Constraints.sw:24`, `:70`, `:100`, …) needs it
defaulted or added. S1 decides; no theorem effect.

**F11 (small).** `problem.variables` may repeat a variable; today `toSet` handles it
(`Constraints.sw:173`). The built index and the counters must count each once. A variable
declared `Among ∅` is legal today (no solutions, `Complete []`, no `Conflict`); the new
`WellFormed` must not require `Within` sets to be non-empty, and compile must not turn it
into a `Conflict`.

## Pins for stage briefs

**P1 (S2; the spec).** Prove, with no hypotheses, in the new solver:

```
theorem ConstraintProblem.solutionIff ∀ [auto ordV: Ord v] [auto ordD: Ord d]
    (problem: ConstraintProblem v d) (a: Assignment v d):
    problem.Solution a ↔
      (∀ (x: v) => x ∈ problem.variables → ∃ (value: d) => a.get x = Some value
          ∧ ∀ (all: Set d) => problem.values x = Among all → value ∈ all)
      ∧ (∀ (x: v) => x ∉ problem.variables → a.get x = None)
      ∧ ∀ (c: Constraint v d) => c ∈ problem.constraints → c.holds a
```

It mentions no store and no index, so it shows `Solution` means today's thing for every
problem, whatever `index` it names. Better still, make this the definition of `Solution`
and derive `problem.store.Admits a` from it. Day 7's `locationsSolution` then goes through
it instead of unfolding the store. (The same statement is provable of today's solver from
`Constraints.sw:115-121` and `:172-184`; that is the check that the meaning is kept.)

**P2 (S2, S4).** `Store.WellFormed` may be strengthened only if
`ConstraintProblem.storeWellFormed` stays unconditional:
`Store.WellFormed v d problem.store` for every problem, including repeated variables,
`Among ∅`, a given index that misses variables (fallback) and one that numbers
non-variables (`Absent`). `Propagator.Lawful` is, exactly:

```
∀ (store: Store v d) (changed: Set v) (a: Assignment v d) => Store.WellFormed v d store
  → store.Admits a → holds a
  → ∃ (next: Store v d) (narrowed: List v) => store.applyAll (p.run store changed) = Ok (next, narrowed)
    ∧ next.Admits a
```

with `Store.applyAll` keeping today's result type in statements (see P5). No top theorem,
`…Lawful` or `…NeedsScope` theorem gains a hypothesis; a lane that needs one stops (D3688).

**P3 (S1, S5).** `searchFrom`, `solutions`, `solutionsUpTo` and `only` all take `branchOn`,
defaulting to fewest candidates. Under `InOrder vs` the pick is the first element of `vs`
that is pending with more than one candidate; when there is none, the default pick over
the rest of `pending`; a leaf only when no pending variable has more than one candidate.
Elements of `vs` that aren't pending are skipped. Each search theorem is stated once with
the order universally quantified, and the twelve are its default instances, text unchanged:

```
solutionsComplete (problem) (order: Branching v) (all) (a) (lawful: problem.Lawful)
    (finished: problem.solutions (branchOn := order) = Complete all)
    (solution: problem.Solution a): a ∈ all
solutionsUpToTake (problem) (order) (n):
    (problem.solutionsUpTo n (branchOn := order) |> Completeness.found)
      = (problem.solutions (branchOn := order) |> Completeness.found).take n
```

and likewise `searchFromSound`, `solutionsDistinct`, `solutionsUpToComplete`, `onlyOne`,
`onlySeveral`, `onlyNone`, `onlyUnbounded`. No hypothesis about `order` (not "lists every
variable", not "distinct").

**P4 (S6; the trail theorem).** For the functions that run, with no `lawful` and no other
hypothesis at the top:

```
problem.deduce = problem.deduceCopy
problem.searchFrom limit (branchOn := order) = problem.searchFromCopy limit order
```

as equalities of the whole `Inference` / `Completeness` value (so the `Unbounded` set too),
resting on an inner lemma of the shape: for every store, `searchTrail … store =
(searchCopy … store, store)`, the returned store **equal as a record** to the one passed in
(cells, `unbounded`, `size`, `trail`), on every path, including a branch whose pruning or
propagation fails. `searchCopy` uses the same `Store` type and the same recording `apply`
and `propagate` as the trail search; it differs only in carrying on from the saved store
instead of undoing. The twelve top theorems are then stated about the run-time names
(`problem.deduce`, `problem.solutions`, …), never about `searchCopy`.

**P5 (S1).** Settle the failure path before proofs start: the run-time `apply`, `applyAll`
and `propagate` return the store when they fail. Keep `Store.applyAll: … → Result (Store v
d, List v) v` and `Network.propagate: … → Result (Store v d) (v, Nat)` as the names the
statements use (a projection of the run-time ones is fine), so `Propagator.Lawful`,
`deduceRan` and `linearSystemFree` keep their text. An unchanged pruning must not push on
the trail and must return the store it was given, as today's `narrowTo` does
(`Constraints.sw:131`).

**P6 (S1, S4).** `everything` queues every propagator whose constraint's scope is
non-empty, whether or not its variables are numbered. `deduceRan` keeps its hypotheses
exactly (`Proofs/Propagation.sw:753-767`), with `s.variables = problem.store.variables`
replaced by one named notion used everywhere, e.g. `Store.Has store x` ("`x` has a
non-`Absent` cell"), and proved `problem.store.Has x ↔ x ∈ problem.variables`. `deduceRuns`'
`next.variables = problem.variables.toSet` becomes the same. `WellFormed ∧ Counted` stay
two conjuncts or day 7 is edited; either is fine.

**P7 (S1).** Reads at a variable with no number or an `Absent` cell: `candidates`, `count`,
`value` give `None`, `allows` gives `False`; prunings naming it are no-ops, as today's
`variable ∉ store.variables` cases (`Constraints.sw:135-142`). On `Open`, `Remove` and
`KeepWhere` are no-ops and `Keep` narrows, as today (`:132`, `:140`, `:158`).

**P8 (S1).** Same observable order as today on the ported tests: default pick breaks ties
by `Ord v`, candidates tried in `Set` order, propagators run by scope length then place,
`Conflict` reports the same variable and place. Any deliberate difference is listed in the
S1 report.

**P9 (S3).** Add `Constraint.linearSystemFree` to S3, statement as
`Proofs/LinearFree.sw:372-382` with `p.narrow` read as `p.run`, `s.variables` as in P6, and
`counted` dropped only if `WellFormed` now includes it. S7 checks that no theorem statement
in `aoc/src/Aoc/Year2026/Day07/Proofs/Correct.sw` changes (diff the statements, not the
proofs).

## Do the internal restatements force a top theorem to change?

No, given the pins. The ones that could: `deduceRan` (F5, P6), `applyAll`'s type (F4c, P5),
and `WellFormed` if `storeWellFormed` picked up a condition (P2). `propagateKeeps`,
`propagateSettled` and `deduceRuns` carry over with `WellFormed` read in the new sense.
`NarrowedTo`'s `next.values = store.values ∧ next.variables = store.variables`
(`Proofs/Search.sw:12-15`) becomes "same index and same `Absent` cells"; `KeepsWithin` and
`SettledOff`'s `store.domains.get x = Some (Within cs)` (`:258`, `:957`) become "cell is
`Within`". All internal.

## Not checked

Nothing was compiled; `solutionIff` and the P3 statements are written from reading, not
elaborated. I didn't read the SW-6601 prototypes, `Proofs/StoreCounts.sw` bodies, or
`LinearComplete.sw`. Whether record literals can default the `index` field I didn't look up.
