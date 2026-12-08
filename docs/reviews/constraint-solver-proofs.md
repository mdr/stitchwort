# Proving the constraint solver and day 7 (Fable, 7 Dec 2026)

What to prove about `Aoc.Common.Constraints`, `Aoc.Common.Linear` and AoC 2026
day 7, as theorem statements, before any proving starts. Paper only: nothing
was run or edited. Design history: [constraint-solver-review.md](constraint-solver-review.md).

**Decisions (Matt, 7 Dec 2026):** Fable's recommendations on all six
questions at the end, taken without detailed scrutiny ("I'm happy to proceed
with Fable's recommendation, I've not scrutinised in detail"). Work steps 1-5
(gap fixes and `VectorSpace` laws, store lemmas, propagation and `deduce`,
per-propagator laws, linear elimination) go ahead now; 6-8 (day 7, search,
witness) later.

**Outcome (8 Dec 2026):** all eight steps are proved (SW-6238 to SW-6243,
SW-6247, SW-6274, SW-6277). Decision 3 was reversed: Matt said to prove the
algorithms as written and never add code to ease a proof (relayed by the AoC
2018 session). So no witness was added to `locate`; instead step 8 proved
elimination complete (`Linear.solveConsistent`: when `solve` answers, some
assignment balances every equation, in `aoc/src/Aoc/Common/Proofs/LinearComplete.sw`),
and `locateConsistent` follows from it. The sections below keep the original
plan; where they say "witness", read "elimination completeness".


## 1. Solver, generic (`Aoc.Common.Proofs/Constraints.sw`)

Definitions (*new*):

```stitchwort
--| The store's domains are consistent with the declared values.
type Store.WellFormed (v d: Type) (store: Store v d): Prop = {
  withinDeclared: ∀ (x: v) (cs all: Set d) => store.domains.get x = Some (Within cs) → store.values x = Among all → cs ⊆ all,
  excludingDeclared: ∀ (x: v) (removed: Set d) => store.domains.get x = Some (Excluding removed) →
    ∃ (all: Set d) => store.values x = Among all ∧ removed ⊆ all,
  onlyVariables: ∀ (x: v) => x ∉ store.variables → store.domains.get x = None
}

--| "Within the store": exactly the store's variables, each at an allowed value.
def Store.Admits (store: Store v d) (a: Assignment v d): Prop :=
  (∀ (x: v) => x ∈ store.variables → ∃ (value: d) => a.get x = Some value ∧ store.allows x value)
  ∧ (∀ (x: v) => x ∉ store.variables → a.get x = None)

--| The propagator law, as the `Propagator` doc words it.
def Propagator.Lawful (holds: Assignment v d → Bool) (p: Propagator v d): Prop :=
  ∀ (store: Store v d) (changed: Set v) (a: Assignment v d) => Store.WellFormed v d store → store.Admits a → holds a →
    ∃ (next: Store v d) (narrowed: List v) => store.applyAll (p.narrow store changed) = Ok (next, narrowed) ∧ next.Admits a

--| A solution: exactly the variables, each at a declared value, every constraint holding.
def Problem.Solution (problem: Problem v d) (a: Assignment v d): Prop :=
  problem.store.Admits a ∧ ∀ (c: Constraint v d) => c ∈ problem.constraints → c.holds a

def Problem.Lawful (problem: Problem v d): Prop :=
  ∀ (c: Constraint v d) (p: Propagator v d) => c ∈ problem.constraints → p ∈ c.propagators → p.Lawful c.holds
```

- **No extra keys.** `Admits` must forbid them. `Store.value` answers for an undeclared variable declared `Among {c}`, so `forward` would otherwise prune on a value the assignment doesn't have.
- **Undeclared variables.** `Solution` is `holds` alone. "Never holds" is true of every constructor but not of a hand-made `holds`, so it is a per-constructor fact (`Constraint.NeedsScope`, layer 2). Putting it in `Solution` would make search soundness false.
- **`size` and `unbounded`.** No theorem below needs them correct. They decide only termination (already checked) and how much is pruned.

Theorems, all with `[auto ordV: Ord v] [auto ordD: Ord d]`:

```stitchwort
--| A pruning that permits `a` keeps it. Pruning.Permits is new; it is trivially true off store.variables.
theorem Store.applyAllAdmits ∀ (store: Store v d) (prunings: List (Pruning v d)) (a: Assignment v d)
    (wf: Store.WellFormed v d store) (within: store.Admits a)
    (permits: ∀ (p: Pruning v d) => p ∈ prunings → p.Permits store a):
    ∃ (next: Store v d) (narrowed: List v) => store.applyAll prunings = Ok (next, narrowed) ∧ next.Admits a

--| Prunings keep a store well formed.
theorem Store.applyWellFormed ∀ (store next: Store v d) (p: Pruning v d)
    (wf: Store.WellFormed v d store) (applied: store.apply p = Some next): Store.WellFormed v d next

--| A settled variable's value is every admitted assignment's value.
theorem Store.valueAdmits ∀ (store: Store v d) (a: Assignment v d) (x: v) (value: d) (wf: Store.WellFormed v d store)
    (within: store.Admits a) (declared: x ∈ store.variables) (settled: store.value x = Some value): a.get x = Some value

--| Propagation keeps every solution, and so never fails while one is within the store.
theorem Propagation.Network.propagateKeeps ∀ (problem: Problem v d) (agenda: Propagation.Agenda v) (store: Store v d)
    (a: Assignment v d) (lawful: problem.Lawful) (wf: Store.WellFormed v d store) (solution: problem.Solution a)
    (within: store.Admits a):
    ∃ (next: Store v d) => problem.network.propagate agenda store = Ok next ∧ next.Admits a ∧ Store.WellFormed v d next

--| What `deduce` settles, every solution has.
theorem Problem.deduceForced ∀ (problem: Problem v d) (known a: Assignment v d) (x: v) (value: d)
    (lawful: problem.Lawful) (deduced: problem.deduce = Deduced known) (solution: problem.Solution a)
    (settled: known.get x = Some value): a.get x = Some value

--| A conflict means no solution.
theorem Problem.deduceConflict ∀ (problem: Problem v d) (x: v) (place: Nat) (a: Assignment v d)
    (lawful: problem.Lawful) (conflict: problem.deduce = Conflict x place): ¬problem.Solution a

--| Everything search returns is a solution, with or without a limit, finished or not; no lawfulness needed.
theorem Problem.searchFromSound ∀ (problem: Problem v d) (limit: Option Nat) (a: Assignment v d)
    (found: a ∈ problem.searchFrom limit |> Completeness.found): problem.Solution a   -- Completeness.found: new accessor

--| A finished unlimited search found every solution.
theorem Problem.solutionsComplete ∀ (problem: Problem v d) (all: List (Assignment v d)) (a: Assignment v d)
    (lawful: problem.Lawful) (finished: problem.solutions = Complete all) (solution: problem.Solution a): a ∈ all

theorem Problem.solutionsDistinct ∀ (problem: Problem v d): (problem.solutions |> Completeness.found).Distinct

--| A limit only truncates.
theorem Problem.solutionsUpToTake ∀ (problem: Problem v d) (n: Nat):
    (problem.solutionsUpTo n |> Completeness.found) = (problem.solutions |> Completeness.found).take n

--| Under a limit, `Complete` means "all" only if the limit wasn't reached.
theorem Problem.solutionsUpToComplete ∀ (problem: Problem v d) (n: Nat) (found: List (Assignment v d)) (a: Assignment v d)
    (lawful: problem.Lawful) (finished: problem.solutionsUpTo n = Complete found) (room: found.length < n)
    (solution: problem.Solution a): a ∈ found
```

`only`, one theorem per outcome:

```stitchwort
theorem Problem.onlyOne ∀ … (lawful: problem.Lawful) (one: problem.only = Complete (OneSolution s)):
    problem.Solution s ∧ ∀ (t: Assignment v d) => problem.Solution t → t = s
theorem Problem.onlySeveral ∀ … (two: problem.only = Complete (SeveralSolutions s t)):
    problem.Solution s ∧ problem.Solution t ∧ s ≠ t                       -- no lawfulness
theorem Problem.onlyNone ∀ … (lawful: problem.Lawful) (none: problem.only = Complete NoSolution): ¬problem.Solution a
```

`Unbounded variables found` promises only soundness and `found.length ≤ 1`.

## 2. Per propagator

Each is `(Propagator.X …).Lawful (Constraint.Y …).holds`, proved through `applyAllAdmits` and `valueAdmits`.

- **`forward`, `full`:** lawful for `(Constraint.link first second related _).holds`, with no premise.
- **`byNeighbours`:** needs `(near: ∀ (one other: d) => related one other → other ∈ neighboursOf one ∧ one ∈ neighboursOf other)`.
- **`different`, `is`, `equation deductions`, `allDifferent`:** `problem`-free statements of the form `∀ (p: Propagator v d) => p ∈ (Constraint.is x value).propagators → p.Lawful (Constraint.is x value).holds`. `allDifferent` needs gap G1.
- **`checkOnly`:** vacuous.
- **`Constraint.NeedsScope c`:** `∀ a x => x ∈ c.scope → a.get x = None → c.holds a = False`, for every constructor. Exception: `linearSystem` after `fromTerms` cancels a name, which is correct, because the name is then not in scope.

Linear (`Proofs/Linear.sw`), with `[auto space: VectorSpace d]` lawful:

```stitchwort
--| Putting known values in keeps what held.
theorem LinearEquation.givenHolds ∀ (e: LinearEquation v d) (known a: Map v d)
    (agree: ∀ (x: v) (value: d) => known.get x = Some value → a.get x = Some value) (holds: e.holds a): (e.given known).holds a
theorem LinearEquation.scaleHolds ∀ … (holds: e.holds a): (e.scale factor).holds a
theorem LinearEquation.minusHolds ∀ … (one: e.holds a) (two: other.holds a): (e.minus factor other).holds a

--| Every row `reduce` produces holds wherever the inputs do.
theorem Linear.reduceConsequences ∀ (solved rows: Map v (LinearEquation v d)) (pending: List (LinearEquation v d)) (a: Map v d)
    (before: ∀ (row: LinearEquation v d) => row ∈ solved.values → row.holds a)
    (inputs: ∀ (e: LinearEquation v d) => e ∈ pending → e.holds a) (reduced: Linear.reduce solved pending = Some rows):
    ∀ (row: LinearEquation v d) => row ∈ rows.values → row.holds a

--| `None` means the inputs can't all hold.
theorem Linear.reduceNone ∀ … (before) (reduced: Linear.reduce solved pending = None): ¬∀ (e: LinearEquation v d) => e ∈ pending → e.holds a

--| What `solve` fixes, every satisfying assignment has; `None` means none exists.
theorem Linear.solveForced ∀ (equations: List (LinearEquation v d)) (values a: Map v d) (x: v) (value: d)
    (holds: ∀ (e: LinearEquation v d) => e ∈ equations → e.holds a) (solved: Linear.solve equations = Some values)
    (fixed: values.get x = Some value): a.get x = Some value
theorem Linear.solveNone ∀ … (solved: Linear.solve equations = None): ¬∀ (e: LinearEquation v d) => e ∈ equations → e.holds a
```

Then `Constraint.linearSystemLawful`, with `linear` as a corollary.

**`VectorSpace` laws.** Carry them in the interface, as `CommutativeRing` does, with std's `Neg` as parent (it brings `Add`'s zero, assoc and comm, `Sub.addSub` and `addNeg`):

```stitchwort
interface VectorSpace (d: Type) = {
  neg: Neg d, scale: Rat → d → d,
  scaleOne: ∀ (x: d) => scale 1 x = x,
  scaleMul: ∀ (p q: Rat) (x: d) => scale (p * q) x = scale p (scale q x),
  scaleAdd: ∀ (p: Rat) (x y: d) => scale p (x + y) = scale p x + scale p y,
  addScale: ∀ (p q: Rat) (x: d) => scale (p + q) x = scale p x + scale q x
}
```

All four are used, plus `Rat.invMul`. `Place` then needs `Add`, `Sub` and `Neg` instances; the laws follow componentwise from `Rat`'s.

## 3. Day 7 (`Day07/Proofs.sw`)

```stitchwort
--| Where every location is.
type Placement = LocationName → Place

--| The instruction is true of the placement, in the puzzle's words.
def Placement.Satisfies (placement: Placement) (instruction: Instruction): Prop :=
  match instruction.description with
    | At place => placement instruction.location = place
    | OffsetFrom offset origin => placement instruction.location = placement origin + offset
    | Between first second => placement instruction.location = (placement first + placement second).scale (1 / 2)

--| The placement as an assignment of `names` (new: names.map (n => (n, placement n)) |> .toMap).
def Placement.on (placement: Placement) (names: List LocationName): Assignment LocationName Place

--| The equation says what the instruction says.
theorem Instruction.equationHolds ∀ (instruction: Instruction) (placement: Placement) (names: List LocationName)
    (covers: ∀ (n: LocationName) => n ∈ instruction.equation.terms.keys → n ∈ names):
    instruction.equation.holds (placement.on names) ↔ placement.Satisfies instruction

--| If `locate` answers, every placement obeying the instructions puts the location there.
theorem locateForced ∀ (instructions: List Instruction) (location: LocationName) (x y: Int) (placement: Placement)
    (answered: Fail.toResult (() => locate instructions location) = Ok (x, y))
    (obeys: ∀ (i: Instruction) => i ∈ instructions → placement.Satisfies i):
    placement location = { x = x.toRat, y = y.toRat }
```

`solvePart1Forced` and `solvePart2Forced` are `locateForced` at `LocationName "SHOVEL"` and `"X"`.

The placement must be a total function. "A is 0,0 from A" cancels to `0 = 0`, which holds for a map missing A, so a map-based spec would break the ↔.

**Existence.** `locateForced` is vacuous for contradictory instructions.

- **The brief's final check can't work.** `deduce` leaves locations unsettled, so not every instruction can be evaluated.
- **Elimination completeness** would do it, but needs the reduced-row invariant and "rows imply the originals".
- **Recommended: a checked witness.** A *new* `Linear.witness equations: Option (Map v d)` sets free variables to zero and pivots to their constants, then returns the map only if every equation `.holds` it. Soundness is by construction. `locate` fails if it is `None`.

```stitchwort
--| An answer comes with a placement that obeys every instruction.
theorem locateConsistent ∀ … (answered: … = Ok (x, y)):
    ∃ (placement: Placement) => ∀ (i: Instruction) => i ∈ instructions → placement.Satisfies i
```

The cost is one more elimination per run, unmeasured (the whole of part 2 takes about 2 s per the review). Completeness later makes the new failure branch provably dead.

**Failure messages.**

- **Either conflict message:** `locateConflict` says no placement obeys all instructions. That instruction N is itself at fault is false (it conflicts with values other instructions settled), so nothing is claimed about N.
- **"isn't at a whole point":** every obeying placement puts it at a place that is no `(x.toRat, y.toRat)`.
- **"doesn't fix where":** nothing today. "Two obeying placements differ there" needs elimination completeness.

## Gaps

| # | Problem | Smallest change | Behaviour |
|---|---|---|---|
| G1 | `allDifferent`'s `narrow` trusts `changed`. Told a settled variable outside its list, it removes that value everywhere, so the law "whatever it is told changed" is false. | Build `newly` from `variables.filter (· ∈ changed)`. | Same in the solver, which passes only scope variables. |
| G2 | `Linear.solve` reads `[(variable, _)]` as coefficient one. True only under the invariant "each row has 1 at its key and no other pivot". | Match `[(variable, coefficient)]` with `coefficient == 1`. | Same. Soundness then needs only `reduceConsequences`. |
| G3 | `Problem.leaf` shows "all settled" by comparing sizes, a cardinality argument over a list with duplicates. | `problem.variables.all (x => (store.value x).isSome)`. | Same. |
| G4 | The docs of `Problem` and `Constraint` state "never holds" and "reads only scope" as facts; they are obligations. | Doc wording. | None. |
| G5 | `Completeness`'s doc says "whether search finished", but under a limit `Complete` can mean "stopped at the limit". | Doc wording, or a third constructor. | None for the doc fix. |

Not gaps:

- **`Store.apply`'s `Excluding`/`Within` switch and `size` arithmetic.** Correct given `removed ⊆ all`, which `newly`'s filter maintains, and no theorem depends on `size`.
- **`applyAll`'s narrowed list and `propagate` discarding an unfallen store.** They affect strength only.
- **`linearSystem` with an empty scope and a contradiction.** It emits nothing: weak, but sound.

Std lemmas I didn't find by name (flag for std): `Rat.toIntChecked x = Some n → x = Rat.ofInt n`, and `xs.toSet.size = xs.length → xs.Distinct`. `Map.ext`, `Map.getFromListWith`, `Map.getFilter`, `Map.foldLeftToList` and `Set.toListDistinct` exist.

## Order and size (agent time, rough)

1. G1–G3, the `VectorSpace` laws and instances: Sonnet, 20 min.
2. `Store` lemmas (`applyAllAdmits`, `applyWellFormed`, `valueAdmits`): Opus, 45 min. The `Remove` case split is the bulk.
3. `propagateKeeps`, `deduceForced`, `deduceConflict`: Sonnet, 30 min.
4. Per-propagator laws and `NeedsScope`: Sonnet, 45 min. `allDifferent` is the longest.
5. Linear: `sum` under `given`, `minus` and `scale` is the hard part (folds over maps rebuilt by inserts): Opus, 90 min. `reduceConsequences`, `solveForced` and `linearSystemLawful` follow: 30 min.
6. Day 7 (`equationHolds`, `locateForced`, conflict and whole-point theorems): Sonnet, 40 min. It can start on step 3's statements.
7. Search soundness, then completeness, `take` and `only`. The invariant is "non-pending variables stay settled": Opus, 90 min. Day 7 doesn't need it.
8. Witness and `locateConsistent`: Sonnet, 30 min. (Done instead as elimination completeness plus `locateConsistent`, no witness: SW-6277.)

Later: elimination completeness and "doesn't fix where" (Opus, hard).

## Decisions for Matt

1. Is `Solution` defined by `holds` alone, with "undeclared never holds" a per-constructor law? [rec: yes]
2. Does `VectorSpace` carry its laws as fields with `Neg` as parent, so `Place` gets `+` and `-`? [rec: yes]
3. Existence: add the checked witness to `locate`, with its new failure? [rec: yes, and remove the check once completeness is proved] **Reversed (Matt, 8 Dec): prove the code as written; done through elimination completeness, SW-6277.**
4. G5: reword the doc, or add a `Limited` outcome? [rec: doc only, since `only` is unaffected]
5. Prove search completeness now, though day 7 only needs `deduce`? [rec: yes, after day 7's theorems, since day 6's swap waits on it]
6. Should the conflict message stop naming an instruction as the culprit? [rec: keep, reworded "at instruction N"]