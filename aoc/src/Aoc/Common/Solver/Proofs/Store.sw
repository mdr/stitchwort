--| Facts about the array solver's store (`Aoc.Common.Solver`): what an assignment within the
--| store is, the store's invariant, and what one pruning does: it keeps the invariant, keeps every
--| assignment it permits, lowers the counters when it writes, and keeps settled variables settled.
--| Stage S2 of docs/proposals/array-solver.md, with the statements pinned by
--| docs/reviews/SW-6614-array-solver-statements.md (P1, P2, P6).

namespace Aoc.Common.Solver.Proofs
import Aoc.Common (Assignment, Pruning, Values)
import Aoc.Common.Solver (..)
import Std (Array, Bool, DecEq, Eq, Graph, List, Nat, Option, Result, Set, Void)

-- Definitions

--| What a cell lets its variable take: `Store.allows` on the cell itself.
def Cell.allows [auto ordD: Ord d] (cell: Cell d) (value: d): Bool := match cell with
  | Within candidates => value ∈ candidates
  | Open => True
  | Absent => False

--| "Within the store": exactly the store's variables, each at a value it allows.
def Store.Admits [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (a: Assignment v d): Prop :=
  (∀ (x: v) => store.Has x → ∃ (value: d) => a.get x = Some value ∧ store.allows x value)
    ∧ (∀ (x: v) => ¬store.Has x → a.get x = None)

--| A solution: exactly the variables, each at a declared value, every constraint holding. It
--| names no store and no index, so it means the same whatever index the problem gives; the store
--| admits exactly these assignments (`ConstraintProblem.solutionStoreIff`).
def ConstraintProblem.Solution [auto ordV: Ord v] [auto ordD: Ord d]
    (problem: ConstraintProblem v d) (a: Assignment v d):
    Prop :=
  (∀ (x: v) => x ∈ problem.variables
    → ∃ (value: d) => a.get x = Some value ∧ ∀ (all: Set d) => problem.values x = Among all → value ∈ all)
    ∧ (∀ (x: v) => x ∉ problem.variables → a.get x = None)
    ∧ ∀ (c: Constraint v d) => c ∈ problem.constraints → c.holds a

--| The propagator law, as the `Propagator` doc words it: whatever it is told changed, its
--| prunings keep every assignment within the store that satisfies `holds`.
def Propagator.Lawful [auto ordV: Ord v] [auto ordD: Ord d] (p: Propagator v d) (holds: Assignment v d → Bool): Prop :=
  ∀ (store: Store v d) (changed: Set v) (a: Assignment v d) => Store.WellFormed v d store
    → store.Admits a
    → holds a
    → ∃ (next: Store v d) (narrowed: List v) => store.applyAll (p.run store changed) = Ok (next, narrowed)
      ∧ next.Admits a

--| Every propagator of every constraint is lawful for its constraint's `holds`.
def ConstraintProblem.Lawful [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d): Prop :=
  ∀ (c: Constraint v d) (p: Propagator v d) => c ∈ problem.constraints → p ∈ c.propagators → p.Lawful c.holds

--| Whether the pruning leaves `value` among its variable's candidates.
def Pruning.keepsValue [auto ordD: Ord d] (pruning: Pruning v d) (value: d): Bool := match pruning with
  | Remove _ values => value ∉ values
  | Keep _ values => value ∈ values
  | KeepWhere _ keep => keep value

--| The pruning keeps the value `a` gives its variable, when that is one of the store's variables.
def Pruning.Permits [auto ordV: Ord v] [auto ordD: Ord d] (pruning: Pruning v d) (store: Store v d) (a: Assignment v d):
    Prop :=
  store.Has pruning.variable → ∀ (value: d) => a.get pruning.variable = Some value → pruning.keepsValue value

--| One candidate left.
def Store.Settled [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (x: v): Prop := store.count x = Some 1

def Store.KeepsSettled [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d): Prop :=
  ∀ (x: v) => store.Settled x → next.Settled x

--| Propagation's test for progress.
def Store.Smaller [auto ordV: Ord v] [auto ordD: Ord d] (next store: Store v d): Prop :=
  next.unbounded < store.unbounded ∨ (next.unbounded = store.unbounded ∧ next.size < store.size)

--| What a write by `Store.step` makes of the store: the variable numbered `number` keeps `kept`,
--| the old cell goes on the trail, and the counters move by the candidates it lost.
def Store.Wrote [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d) (number: Nat) (kept: Set d): Prop :=
  next.index = store.index
    ∧ next.cells = store.cells.set number (Within kept)
    ∧ next.trail = [(number, store.cells.getOr number Absent), ..store.trail]
    ∧ next.logged = store.logged + 1
    ∧ (store.cells.getOr number Absent = Open
      ∧ next.unbounded = store.unbounded - 1
      ∧ next.size = store.size + kept.size
      ∨ ∃ (before: Set d) => store.cells.getOr number Absent = Within before
        ∧ kept.size ≠ before.size
        ∧ next.unbounded = store.unbounded
        ∧ next.size = store.size - (before.size - kept.size))

-- Reading cells

theorem Store.cellOf ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (x: v) (number: Nat)
    (numbered: store.index.number x = Some number):
    store.cell x = store.cells.getOr number Absent :=
  rewrite numbered

theorem Store.cellUnnumbered ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (x: v)
    (unnumbered: store.index.number x = None):
    store.cell x = Absent :=
  rewrite unnumbered

theorem Store.allowsCell ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (x: v) (value: d):
    store.allows x value = (store.cell x).allows value :=
  match c: store.cell x with
    | Within candidates => byComputing
    | Open => byComputing
    | Absent => byComputing

theorem Store.hasOfCell ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (x: v) (cell: Cell d)
    (there: store.cell x = cell)
    (present: cell ≠ Absent):
    store.Has x :=
  match cell with
    | Within candidates => rewrite there
    | Open => rewrite there
    | Absent => Void.impossible (present byComputing)

theorem Store.cellOfHas ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (x: v) (has: store.Has x):
    store.cell x ≠ Absent :=
  absent => Bool.falseNotTrue (rewrite absent at has then has)

--| A cell other than `Absent` that `getOr` finds is in range.
theorem getOrInside ∀ [auto ordD: Ord d] (cells: Array (Cell d)) (number: Nat)
    (present: cells.getOr number Absent ≠ Absent):
    number < cells.size :=
  if inside: number < cells.size then inside
  else
    let past := Array.getPast cells number (Nat.leOfNotLt number cells.size inside)
    Void.impossible (present (rewrite Array.getOrGet cells number Absent, past))

--| Two variables with one number are one variable: the index's `roundTrip`.
theorem indexSameNumber ∀ [auto ordV: Ord v] (index: Graph.Index v) (x y: v) (number: Nat)
    (first: index.number x = Some number)
    (second: index.number y = Some number):
    x = y :=
  Option.someInjective (Eq.trans (index.roundTrip x number first).flipped (index.roundTrip y number second))

-- What a pruning keeps

--| The candidates a pruning keeps of a cell are those the cell allows and the pruning keeps.
theorem Pruning.keepsIff ∀ [auto ordV: Ord v] [auto ordD: Ord d] (p: Pruning v d) (cell: Cell d)
    (kept: Set d) (value: d)
    (keeping: p.keeps cell = Some kept):
    value ∈ kept ↔ (cell.allows value ∧ p.keepsValue value) :=
  match p, cell with
    | Keep x values, Within candidates =>
      let same: values.filter (∈ candidates) = kept := Option.someInjective keeping
      rewrite <- same then
        {
          forward = held =>
            let (inValues, inCandidates) := (Set.containsFilterIff values value (∈ candidates)).forward held
            (inCandidates, inValues),
          backward = (inCandidates, inValues) =>
            (Set.containsFilterIff values value (∈ candidates)).backward (inValues, inCandidates)
        }
    | Keep x values, Open =>
      let same: values = kept := Option.someInjective keeping
      rewrite <- same then { forward = held => (byComputing, held), backward = (_, held) => held }
    | KeepWhere x keep, Within candidates =>
      let same: candidates.filter keep = kept := Option.someInjective keeping
      rewrite <- same then Set.containsFilterIff candidates value keep
    | Remove x values, Within candidates =>
      match some: values.any (∈ candidates) with
        | True =>
          let same: candidates.difference values = kept := Option.someInjective keeping
          rewrite <- same then
            {
              forward = held =>
                let (inCandidates, out) := (Set.containsDifferenceIff candidates value values).forward held
                (inCandidates, Bool.notOfFalse _ out),
              backward = (inCandidates, out) =>
                (Set.containsDifferenceIff candidates value values).backward (inCandidates, Bool.notTrue _ out)
            }

--| What a pruning keeps of a `Within` cell is among its candidates.
theorem Pruning.keptWithin ∀ [auto ordV: Ord v] [auto ordD: Ord d] (p: Pruning v d) (before kept: Set d)
    (keeping: p.keeps (Within before) = Some kept):
    kept ⊆ before :=
  value held => ((Pruning.keepsIff p (Within before) kept value keeping).forward held).left

--| A pruning leaves an `Absent` cell as it is.
theorem Pruning.keepsPresent ∀ [auto ordV: Ord v] [auto ordD: Ord d] (p: Pruning v d) (cell: Cell d) (kept: Set d)
    (keeping: p.keeps cell = Some kept):
    cell ≠ Absent :=
  absent => Option.noneNotSome kept (rewrite absent at keeping then keeping)

-- One step

--| Every way `Store.step` can go: it leaves the store as it is (the variable has no number, or the
--| pruning leaves its cell as it is, or keeps all its candidates), or finds that the pruning would
--| empty its variable and writes nothing, or writes what the pruning keeps.
theorem Store.stepShape ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (p: Pruning v d):
    ((store.step p).snd = Unchanged
      ∧ (store.step p).fst = store
      ∧ (store.index.number p.variable = None
        ∨ ∃ (number: Nat) => store.index.number p.variable = Some number
          ∧ (p.keeps (store.cells.getOr number Absent) = None
            ∨ ∃ (kept before: Set d) => p.keeps (store.cells.getOr number Absent) = Some kept
              ∧ kept.isEmpty = False
              ∧ store.cells.getOr number Absent = Within before
              ∧ kept.size = before.size)))
      ∨ ((store.step p).snd = Emptied
        ∧ (store.step p).fst = store
        ∧ ∃ (number: Nat) (kept: Set d) => store.index.number p.variable = Some number
          ∧ p.keeps (store.cells.getOr number Absent) = Some kept
          ∧ kept.isEmpty = True)
      ∨ ((store.step p).snd = Narrowed
        ∧ ∃ (number: Nat) (kept: Set d) => store.index.number p.variable = Some number
          ∧ p.keeps (store.cells.getOr number Absent) = Some kept
          ∧ kept.isEmpty = False
          ∧ Store.Wrote store (store.step p).fst number kept) :=
  match store with
    | { index, cells, unbounded, size, trail, logged } =>
      match n: index.number p.variable with
        | None => Inl (byComputing, byComputing, Inl n)
        | Some number =>
          match k: p.keeps (cells.getOr number Absent) with
            | None => Inl (byComputing, byComputing, Inr (number, n, Inl k))
            | Some kept =>
              match e: kept.isEmpty with
                | True => Inr (Inl (byComputing, byComputing, (number, kept, n, k, e)))
                | False =>
                  match o: cells.getOr number Absent with
                    | Within before =>
                      match s: kept.size == before.size with
                        | True => Inl (
                          byComputing,
                          byComputing,
                          Inr (number, n, Inr (kept, before, k, e, byComputing, DecEq.sound s))
                        )
                        | False =>
                          Inr
                            (Inr (
                              byComputing,
                              (
                                number,
                                kept,
                                n,
                                k,
                                e,
                                (
                                  byComputing,
                                  byComputing,
                                  byComputing,
                                  byComputing,
                                  Inr (
                                    before,
                                    byComputing,
                                    same => DecEq.soundFalse _ _ s same,
                                    byComputing,
                                    byComputing
                                  )
                                )
                              )
                            ))
                    | Open =>
                      Inr
                        (Inr (
                          byComputing,
                          (
                            number,
                            kept,
                            n,
                            k,
                            e,
                            (
                              byComputing,
                              byComputing,
                              byComputing,
                              byComputing,
                              Inl (byComputing, byComputing, byComputing)
                            )
                          )
                        ))

theorem numberCases ∀ [auto ordV: Ord v] (index: Graph.Index v) (x: v) (number: Nat):
    index.number x = Some number ∨ index.number x ≠ Some number :=
  match nx: index.number x with
    | Some m => if same: m = number then Inl (rewrite same) else Inr (e => same (Option.someInjective e))
    | None => Inr (e => Option.noneNotSome number e)

theorem optionCases ∀ (o: Option a): o = None ∨ ∃ (m: a) => o = Some m := match o with
  | None => Inl byComputing
  | Some m => Inr (m, byComputing)

theorem withinNotAbsent ∀ [auto ordD: Ord d] [cs: Set d] (same: Within cs = Absent): Void := cases

theorem unchangedNotEmptied ∀ (same: Unchanged = Emptied): Void := cases

theorem narrowedNotEmptied ∀ (same: Narrowed = Emptied): Void := cases

theorem unchangedNotNarrowed ∀ (same: Unchanged = Narrowed): Void := cases

theorem emptiedNotNarrowed ∀ (same: Emptied = Narrowed): Void := cases

theorem iffRefl ∀ (p: Prop): p ↔ p := { forward = h => h, backward = h => h }

-- After a write

theorem wroteCellAt ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d) (number: Nat) (kept: Set d) (x: v)
    (wrote: Store.Wrote store next number kept)
    (inside: number < store.cells.size)
    (numbered: store.index.number x = Some number):
    next.cell x = Within kept :=
  let (sameIndex, sameCells, _) := wrote
  calc next.cell x
    _ = next.cells.getOr number Absent := Store.cellOf next x number (rewrite sameIndex then numbered)
    _ = Within kept := rewrite sameCells then Array.getOrSet store.cells number (Within kept) Absent inside

theorem wroteCellOther ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d) (number: Nat)
    (kept: Set d) (x: v)
    (wrote: Store.Wrote store next number kept)
    (other: store.index.number x ≠ Some number):
    next.cell x = store.cell x :=
  let (sameIndex, sameCells, _) := wrote
  let numbering := optionCases (store.index.number x)
  match numbering with
    | Inl nx =>
      calc next.cell x
        _ = Absent := Store.cellUnnumbered next x (rewrite sameIndex then nx)
        _ = store.cell x := (Store.cellUnnumbered store x nx).flipped
    | Inr (m, nx) =>
      let apart: m ≠ number := same => other (rewrite nx, same)
      calc next.cell x
        _ = next.cells.getOr m Absent := Store.cellOf next x m (rewrite sameIndex then nx)
        _ = store.cells.getOr m Absent :=
          rewrite sameCells then Array.getOrSetOther store.cells number (Within kept) m Absent apart
        _ = store.cell x := (Store.cellOf store x m nx).flipped

--| `sumBy` after `set` in range: the old element's term out, the new one's in.
theorem sumBySet ∀ (xs: List a) (i: Nat) (value fallback: a) (f: a → Nat)
    (inside: i < xs.length):
    (xs.set i value).sumBy f + f (xs.getOr i fallback) = xs.sumBy f + f value :=
  match xs, i with
    | [x, ..rest], Zero => rewrite List.sumByCons rest value f, List.sumByCons rest x f then arithmetic
    | [x, ..rest], Succ j =>
      let later := sumBySet rest j value fallback f (arithmetic)
      rewrite List.sumByCons (rest.set j value) x f, List.sumByCons rest x f then arithmetic

--| The counters after a write, from what they were: the old cell's terms out, the new one's in.
theorem wroteSums ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d) (number: Nat) (kept: Set d)
    (wrote: Store.Wrote store next number kept)
    (inside: number < store.cells.size):
    next.cells.toList.sumBy Cell.unboundedOf + (store.cells.getOr number Absent).unboundedOf
      = store.cells.toList.sumBy Cell.unboundedOf
      ∧ next.cells.toList.sumBy Cell.sizeOf + (store.cells.getOr number Absent).sizeOf
        = store.cells.toList.sumBy Cell.sizeOf + kept.size :=
  let (_, sameCells, _) := wrote
  let listed: number < store.cells.toList.length := inside
  rewrite sameCells then
    (
      sumBySet store.cells.toList number (Within kept) Absent Cell.unboundedOf listed,
      sumBySet store.cells.toList number (Within kept) Absent Cell.sizeOf listed
    )

-- One step

theorem Store.stepIndex ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (p: Pruning v d):
    (store.step p).fst.index = store.index :=
  match Store.stepShape store p with
    | Inl (_, same, _) => rewrite same
    | Inr (Inl (_, same, _)) => rewrite same
    | Inr (Inr (_, number, kept, n, k, e, wrote)) => wrote.left

--| A step leaves which variables the store has as they were: it writes only `Within` cells, over
--| cells other than `Absent`.
theorem Store.stepHas ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (p: Pruning v d) (x: v):
    (store.step p).fst.Has x ↔ store.Has x :=
  match Store.stepShape store p with
    | Inl (_, same, _) => rewrite same then iffRefl (store.Has x)
    | Inr (Inl (_, same, _)) => rewrite same then iffRefl (store.Has x)
    | Inr (Inr (_, number, kept, n, k, e, wrote)) =>
      let present := Pruning.keepsPresent p (store.cells.getOr number Absent) kept k
      let inside := getOrInside store.cells number present
      match numberCases store.index x number with
        | Inl atNumber =>
          let after := wroteCellAt store (store.step p).fst number kept x wrote inside atNumber
          {
            forward = _ => Store.hasOfCell store x _ (Store.cellOf store x number atNumber) present,
            backward = _ => Store.hasOfCell (store.step p).fst x _ after withinNotAbsent
          }
        | Inr other =>
          rewrite wroteCellOther store (store.step p).fst number kept x wrote other then iffRefl (store.Has x)

--| A pruning that permits `a` doesn't empty its variable, and keeps `a` within the store.
theorem Store.stepAdmits ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (p: Pruning v d) (a: Assignment v d)
    (within: store.Admits a) (permits: p.Permits store a):
    (store.step p).snd ≠ Emptied ∧ (store.step p).fst.Admits a :=
  match Store.stepShape store p with
    | Inl (unchanged, same, _) => (rewrite unchanged then unchangedNotEmptied, rewrite same then within)
    | Inr (Inl (_, _, number, kept, n, k, empty)) =>
      let old := store.cells.getOr number Absent
      let present := Pruning.keepsPresent p old kept k
      let cellBefore: store.cell p.variable = old := Store.cellOf store p.variable number n
      let has := Store.hasOfCell store p.variable old cellBefore present
      let (value, got, allowed) := within.left p.variable has
      let allowsOld: old.allows value :=
        rewrite Store.allowsCell store p.variable value, cellBefore at allowed then allowed
      let inKept := (Pruning.keepsIff p old kept value k).backward (allowsOld, permits has value got)
      Void.impossible (Bool.falseNotTrue (Eq.trans (Set.notEmptyOfMem kept value inKept).flipped empty))
    | Inr (Inr (narrowed, number, kept, n, k, e, wrote)) =>
      let next := (store.step p).fst
      let old := store.cells.getOr number Absent
      let present := Pruning.keepsPresent p old kept k
      let inside := getOrInside store.cells number present
      (
        rewrite narrowed then narrowedNotEmptied,
        (
          x hasNext =>
            let hasBefore := (Store.stepHas store p x).forward hasNext
            let (value, got, allowed) := within.left x hasBefore
            match numberCases store.index x number with
              | Inl atNumber =>
                let same: x = p.variable := indexSameNumber store.index x p.variable number atNumber n
                let allowsOld: old.allows value :=
                  rewrite Store.allowsCell store x value, Store.cellOf store x number atNumber at allowed then allowed
                let keeps := permits (rewrite <- same then hasBefore) value (rewrite <- same then got)
                let inKept := (Pruning.keepsIff p old kept value k).backward (allowsOld, keeps)
                (
                  value,
                  got,
                  rewrite Store.allowsCell next x value, wroteCellAt store next number kept x wrote inside atNumber then
                    inKept
                )
              | Inr other => (
                value,
                got,
                rewrite Store.allowsCell next x value,
                    wroteCellOther store next number kept x wrote other,
                    <- Store.allowsCell store x value then
                  allowed
              ),
          x out => within.right x (has => out ((Store.stepHas store p x).backward has))
        )
      )

--| What a pruning writes is among the old cell's candidates, if it had any, and so it has no more.
theorem wroteNoMore ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d) (p: Pruning v d)
    (number: Nat) (kept before: Set d)
    (k: p.keeps (store.cells.getOr number Absent) = Some kept)
    (old: store.cells.getOr number Absent = Within before):
    kept.size ≤ before.size :=
  Set.sizeSubset before kept (Pruning.keptWithin p before kept (rewrite old at k then k))

--| A step keeps the store well formed.
theorem Store.stepWellFormed ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (p: Pruning v d)
    (wf: Store.WellFormed v d store):
    Store.WellFormed v d (store.step p).fst :=
  match Store.stepShape store p with
    | Inl (_, same, _) => rewrite same then wf
    | Inr (Inl (_, same, _)) => rewrite same then wf
    | Inr (Inr (_, number, kept, n, k, e, wrote)) =>
      let next := (store.step p).fst
      let (sameIndex, sameCells, _, _, counters) := wrote
      let present := Pruning.keepsPresent p (store.cells.getOr number Absent) kept k
      let inside := getOrInside store.cells number present
      let (unboundedSum, sizeSum) := wroteSums store next number kept wrote inside
      let (unboundedRight, sizeRight) := wf.counted
      {
        sized = rewrite sameCells, sameIndex, Array.sizeSet store.cells number (Within kept) then wf.sized,
        numbered = (m cell got notAbsent =>
          if same: m = number then (p.variable, rewrite sameIndex, same then n)
          else
            let before: store.cells.get m = Some cell :=
              rewrite sameCells, Array.getSetOther store.cells number (Within kept) m same at got then got
            rewrite sameIndex then wf.numbered m cell before notAbsent),
        counted = match counters with
          | Inl (old, fewer, grown) =>
            let oldTerms: (store.cells.getOr number Absent).unboundedOf = 1
              ∧ (store.cells.getOr number Absent).sizeOf = 0 :=
              rewrite old then (byComputing, byComputing)
            (arithmetic [oldTerms.left], arithmetic [oldTerms.right])
          | Inr (before, old, apart, same, shrunk) =>
            let oldTerms: (store.cells.getOr number Absent).unboundedOf = 0
              ∧ (store.cells.getOr number Absent).sizeOf = before.size :=
              rewrite old then (byComputing, byComputing)
            let noMore := wroteNoMore store next p number kept before k old
            (arithmetic [oldTerms.left], arithmetic [oldTerms.right])
      }

--| A step that writes lowers the counters; one that doesn't leaves the store as it was.
theorem Store.stepOrder ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (p: Pruning v d)
    (wf: Store.WellFormed v d store):
    ((store.step p).snd ≠ Narrowed ∧ (store.step p).fst = store)
      ∨ ((store.step p).snd = Narrowed ∧ Store.Smaller (store.step p).fst store) :=
  match Store.stepShape store p with
    | Inl (unchanged, same, _) => Inl (rewrite unchanged then unchangedNotNarrowed, same)
    | Inr (Inl (emptied, same, _)) => Inl (rewrite emptied then emptiedNotNarrowed, same)
    | Inr (Inr (narrowed, number, kept, n, k, e, wrote)) =>
      let next := (store.step p).fst
      let (_, _, _, _, counters) := wrote
      let present := Pruning.keepsPresent p (store.cells.getOr number Absent) kept k
      let inside := getOrInside store.cells number present
      let (unboundedSum, sizeSum) := wroteSums store next number kept wrote inside
      let (unboundedRight, sizeRight) := wf.counted
      Inr (
        narrowed,
        match counters with
          | Inl (old, fewer, _) =>
            let oldTerm: (store.cells.getOr number Absent).unboundedOf = 1 := rewrite old
            Inl (arithmetic)
          | Inr (before, old, apart, same, shrunk) =>
            let oldTerm: (store.cells.getOr number Absent).sizeOf = before.size := rewrite old
            let noMore := wroteNoMore store next p number kept before k old
            let (value, held) := Set.memOfNotEmpty kept e
            let some := Set.sizePositive kept value held
            Inr (same, arithmetic)
      )

--| A step keeps settled variables settled: a settled variable's one candidate is the only one a
--| write could keep, and keeping it changes nothing.
theorem Store.stepKeepsSettled ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (p: Pruning v d):
    store.KeepsSettled (store.step p).fst :=
  match Store.stepShape store p with
    | Inl (_, same, _) => rewrite same then (x settled => settled)
    | Inr (Inl (_, same, _)) => rewrite same then (x settled => settled)
    | Inr (Inr (_, number, kept, n, k, e, wrote)) =>
      let next := (store.step p).fst
      let (_, _, _, _, counters) := wrote
      let present := Pruning.keepsPresent p (store.cells.getOr number Absent) kept k
      let inside := getOrInside store.cells number present
      x settled =>
        match numberCases store.index x number with
          | Inl atNumber =>
            let one: store.count x = Some 1 := settled
            let cellBefore := Store.cellOf store x number atNumber
            match counters with
              | Inl (old, _, _) => Void.impossible (Option.noneNotSome 1 (rewrite cellBefore, old at one then one))
              | Inr (before, old, apart, _, _) =>
                let single: before.size = 1 := Option.someInjective (rewrite cellBefore, old at one then one)
                let noMore := wroteNoMore store next p number kept before k old
                let (value, held) := Set.memOfNotEmpty kept e
                let some := Set.sizePositive kept value held
                Void.impossible (apart (arithmetic))
          | Inr other =>
            let unchanged := wroteCellOther store next number kept x wrote other
            let one: store.count x = Some 1 := settled
            rewrite unchanged then one

theorem Store.smallerTrans ∀ [auto ordV: Ord v] [auto ordD: Ord d] (a b c: Store v d)
    (ab: Store.Smaller a b)
    (bc: Store.Smaller b c):
    Store.Smaller a c :=
  match ab, bc with
    | Inl fewer, Inl fewer2 => Inl (arithmetic)
    | Inl fewer, Inr (equal, _) => Inl (arithmetic)
    | Inr (equal, _), Inl fewer => Inl (arithmetic)
    | Inr (equal, smaller), Inr (equal2, smaller2) => Inr (arithmetic, arithmetic)

-- One pruning

theorem Store.applyStep ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d) (p: Pruning v d)
    (applied: store.apply p = Some next):
    (store.step p).fst = next :=
  match s: store.step p with
    | (stepped, Narrowed) => Option.someInjective applied
    | (stepped, Unchanged) => Option.someInjective applied

theorem Store.applyWellFormed ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d) (p: Pruning v d)
    (wf: Store.WellFormed v d store)
    (applied: store.apply p = Some next):
    Store.WellFormed v d next :=
  rewrite <- Store.applyStep store next p applied then Store.stepWellFormed store p wf

--| A pruning that permits `a` keeps it, and succeeds.
theorem Store.applyAdmits ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (p: Pruning v d)
    (a: Assignment v d) (within: store.Admits a) (permits: p.Permits store a):
    ∃ (next: Store v d) => store.apply p = Some next ∧ next.Admits a :=
  let (notEmptied, admits) := Store.stepAdmits store p a within permits
  match s: store.step p with
    | (stepped, Narrowed) => (stepped, byComputing, admits)
    | (stepped, Unchanged) => (stepped, byComputing, admits)
    | (stepped, Emptied) => Void.impossible (notEmptied byComputing)

--| A pruning permitted against a store admitting `a` is permitted against any store.
theorem permitsAny ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store current: Store v d) (p: Pruning v d)
    (a: Assignment v d) (within: store.Admits a) (permits: p.Permits store a):
    p.Permits current a :=
  _ value got =>
    match m: store.has p.variable with
      | True => permits m value got
      | False =>
        let absent := within.right p.variable (held => Bool.falseNotTrue (Eq.trans m.flipped held))
        Void.impossible (Option.someNotNone value (Eq.trans got.flipped absent))

-- Many prunings

--| The prunings keep the store well formed, whether or not one fails.
theorem Store.applyAllKeepingWellFormed ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d)
    (prunings: List (Pruning v d)) (narrowed: List v)
    (wf: Store.WellFormed v d store):
    Store.WellFormed v d (store.applyAllKeeping prunings (narrowed := narrowed)).fst :=
  match prunings with
    | [] => wf
    | [p, ..rest] =>
      let wfNext := Store.stepWellFormed store p wf
      match s: store.step p with
        | (next, Emptied) => wfNext
        | (next, Narrowed) => Store.applyAllKeepingWellFormed next rest [p.variable, ..narrowed] wfNext
        | (next, Unchanged) => Store.applyAllKeepingWellFormed next rest narrowed wfNext

theorem Store.applyAllKeepingIndex ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d)
    (prunings: List (Pruning v d)) (narrowed: List v):
    (store.applyAllKeeping prunings (narrowed := narrowed)).fst.index = store.index :=
  match prunings with
    | [] => byComputing
    | [p, ..rest] =>
      let same := Store.stepIndex store p
      match s: store.step p with
        | (next, Emptied) => same
        | (next, Narrowed) => Eq.trans (Store.applyAllKeepingIndex next rest [p.variable, ..narrowed]) same
        | (next, Unchanged) => Eq.trans (Store.applyAllKeepingIndex next rest narrowed) same

--| The prunings leave which variables the store has as they were.
theorem Store.applyAllKeepingHas ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d)
    (prunings: List (Pruning v d)) (narrowed: List v) (x: v):
    (store.applyAllKeeping prunings (narrowed := narrowed)).fst.Has x ↔ store.Has x :=
  match prunings with
    | [] => iffRefl (store.Has x)
    | [p, ..rest] =>
      let step := Store.stepHas store p x
      match s: store.step p with
        | (next, Emptied) => step
        | (next, Narrowed) =>
          let later := Store.applyAllKeepingHas next rest [p.variable, ..narrowed] x
          { forward = has => step.forward (later.forward has), backward = has => later.backward (step.backward has) }
        | (next, Unchanged) =>
          let later := Store.applyAllKeepingHas next rest narrowed x
          { forward = has => step.forward (later.forward has), backward = has => later.backward (step.backward has) }

--| Prunings that all permit `a` keep it, and none fails. By induction on the prunings, each step by
--| `Store.stepAdmits`; a pruning permitted against the first store is permitted against every
--| later one (`permitsAny`).
theorem Store.applyAllKeepingAdmits ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store current: Store v d)
    (prunings: List (Pruning v d)) (narrowed: List v) (a: Assignment v d) (within: current.Admits a)
    (original: store.Admits a) (permits: ∀ (p: Pruning v d) => p ∈ prunings → p.Permits store a):
    ∃ (after: List v) => (current.applyAllKeeping prunings (narrowed := narrowed)).snd = Ok after
      ∧ (current.applyAllKeeping prunings (narrowed := narrowed)).fst.Admits a :=
  match prunings with
    | [] => (narrowed, byComputing, within)
    | [p, ..rest] =>
      let (notEmptied, admits) :=
        Store.stepAdmits current p a within (permitsAny store current p a original (permits p (Inl byComputing)))
      match s: current.step p with
        | (next, Emptied) => Void.impossible (notEmptied byComputing)
        | (next, Narrowed) =>
          Store.applyAllKeepingAdmits store next rest [p.variable, ..narrowed] a admits original (q later =>
            permits q (Inr later))
        | (next, Unchanged) =>
          Store.applyAllKeepingAdmits store next rest narrowed a admits original (q later => permits q (Inr later))

--| The prunings lower the counters, or leave the store as it was and narrow nothing.
theorem Store.applyAllKeepingOrder ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d)
    (prunings: List (Pruning v d)) (narrowed: List v)
    (wf: Store.WellFormed v d store):
    ((store.applyAllKeeping prunings (narrowed := narrowed)).fst = store
      ∧ ∀ (after: List v) => (store.applyAllKeeping prunings (narrowed := narrowed)).snd = Ok after → after = narrowed)
      ∨ Store.Smaller (store.applyAllKeeping prunings (narrowed := narrowed)).fst store :=
  match prunings with
    | [] => Inl (byComputing, after ok => (Result.okInjective ok).flipped)
    | [p, ..rest] =>
      let order := Store.stepOrder store p wf
      let wfNext := Store.stepWellFormed store p wf
      match s: store.step p with
        | (next, Emptied) =>
          match order with
            | Inl (_, same) => Inl (same, after bad => Void.impossible (Result.errNotOk bad))
            | Inr (bad, _) => Void.impossible (emptiedNotNarrowed bad)
        | (next, Narrowed) =>
          match order with
            | Inl (bad, _) => Void.impossible (bad byComputing)
            | Inr (_, smaller) =>
              match Store.applyAllKeepingOrder next rest [p.variable, ..narrowed] wfNext with
                | Inl (same, _) => Inr (rewrite same then smaller)
                | Inr smallerStill => Inr (Store.smallerTrans _ next store smallerStill smaller)
        | (next, Unchanged) =>
          match order with
            | Inl (_, same) => rewrite <- same then Store.applyAllKeepingOrder next rest narrowed wfNext
            | Inr (bad, _) => Void.impossible (unchangedNotNarrowed bad)

theorem Store.applyAllKeepingKeepsSettled ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d)
    (prunings: List (Pruning v d)) (narrowed: List v):
    store.KeepsSettled (store.applyAllKeeping prunings (narrowed := narrowed)).fst :=
  match prunings with
    | [] => x settled => settled
    | [p, ..rest] =>
      let keeps := Store.stepKeepsSettled store p
      match s: store.step p with
        | (next, Emptied) => keeps
        | (next, Narrowed) => x settled =>
          Store.applyAllKeepingKeepsSettled next rest [p.variable, ..narrowed] x (keeps x settled)
        | (next, Unchanged) => x settled => Store.applyAllKeepingKeepsSettled next rest narrowed x (keeps x settled)

--| `applyAll`'s result is `applyAllKeeping`'s, when it succeeds.
theorem Store.applyAllKeepingOk ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d)
    (prunings: List (Pruning v d)) (narrowed: List v)
    (applied: store.applyAll prunings = Ok (next, narrowed)):
    store.applyAllKeeping prunings = (next, Ok narrowed) :=
  match r: store.applyAllKeeping prunings with
    | (stepped, Ok after) =>
      Eq.cong ((pair: (Store v d, List v)) => (pair.fst, (Ok pair.snd: Result (List v) v))) (Result.okInjective applied)

--| A pruning that permits `a` keeps it. `Pruning.Permits` is trivially true off the store's
--| variables.
theorem Store.applyAllAdmits ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (prunings: List (Pruning v d))
    (a: Assignment v d) (within: store.Admits a) (permits: ∀ (p: Pruning v d) => p ∈ prunings → p.Permits store a):
    ∃ (next: Store v d) (narrowed: List v) => store.applyAll prunings = Ok (next, narrowed) ∧ next.Admits a :=
  let (after, ok, admits) := Store.applyAllKeepingAdmits store store prunings [] a within within permits
  match r: store.applyAllKeeping prunings with | (next, Ok narrowed) => (next, narrowed, byComputing, admits)

theorem Store.applyAllWellFormed ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d)
    (prunings: List (Pruning v d)) (narrowed: List v)
    (wf: Store.WellFormed v d store)
    (applied: store.applyAll prunings = Ok (next, narrowed)):
    Store.WellFormed v d next :=
  let kept := Store.applyAllKeepingWellFormed store prunings [] wf
  rewrite Store.applyAllKeepingOk store next prunings narrowed applied at kept then kept

theorem Store.applyAllHas ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d) (prunings: List (Pruning v d))
    (narrowed: List v) (x: v)
    (applied: store.applyAll prunings = Ok (next, narrowed)):
    next.Has x ↔ store.Has x :=
  let kept := Store.applyAllKeepingHas store prunings [] x
  rewrite Store.applyAllKeepingOk store next prunings narrowed applied at kept then kept

theorem Store.applyAllIndex ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d)
    (prunings: List (Pruning v d)) (narrowed: List v)
    (applied: store.applyAll prunings = Ok (next, narrowed)):
    next.index = store.index :=
  let kept := Store.applyAllKeepingIndex store prunings []
  rewrite Store.applyAllKeepingOk store next prunings narrowed applied at kept then kept

--| Prunings that succeed lower the counters, or leave the store as it was and narrow nothing; and
--| they keep settled variables settled.
theorem Store.applyAllCounted ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d)
    (prunings: List (Pruning v d)) (narrowed: List v)
    (wf: Store.WellFormed v d store)
    (applied: store.applyAll prunings = Ok (next, narrowed)):
    (next = store ∧ narrowed = [] ∨ Store.Smaller next store) ∧ store.KeepsSettled next :=
  let ran := Store.applyAllKeepingOk store next prunings narrowed applied
  let order := Store.applyAllKeepingOrder store prunings [] wf
  let keeps := Store.applyAllKeepingKeepsSettled store prunings []
  let ordered := rewrite ran at order then order
  let settledKept := rewrite ran at keeps then keeps
  (
    match ordered with
      | Inl (same, none) => Inl (same, none narrowed byComputing)
      | Inr smaller => Inr smaller,
    settledKept
  )

-- Settling

theorem Store.settledValue ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (x: v) (settled: store.Settled x):
    ∃ (value: d) => store.value x = Some value :=
  match c: store.cell x with
    | Within cs =>
      let one: cs.size = 1 := Option.someInjective settled
      match l: cs.toList with
        | [least, ..rest] =>
          let minIs: cs.min = Some least := rewrite Set.minToList cs, l
          (least, rewrite one, minIs)
        | [] =>
          let empty: cs.size = 0 := rewrite Set.sizeToList cs, l
          Void.impossible (arithmetic)

theorem Store.valueSettled ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (x: v) (value: d)
    (found: store.value x = Some value):
    store.Settled x :=
  match c: store.cell x with
    | Within cs =>
      match s: cs.size == 1 with
        | True => rewrite DecEq.sound s

--| A settled variable's value is every admitted assignment's value: its one candidate.
theorem Store.valueAdmits ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (a: Assignment v d) (x: v)
    (value: d) (within: store.Admits a)
    (settled: store.value x = Some value):
    a.get x = Some value :=
  match c: store.cell x with
    | Within cs =>
      let has := Store.hasOfCell store x (Within cs) c withinNotAbsent
      let (given, got, allowed) := within.left x has
      let held: given ∈ cs := rewrite Store.allowsCell store x given, c at allowed then allowed
      match s: cs.size == 1 with
        | True => rewrite got, Set.sizeOneOnlyMin cs value given (DecEq.sound s) settled held

--| Keeping a single value of one of the store's variables settles it, unless that empties it.
theorem Store.stepKeepSettles ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (x: v)
    (value: d) (has: store.Has x)
    (kept: (store.step (Keep x (Set.singleton value))).snd ≠ Emptied):
    (store.step (Keep x (Set.singleton value))).fst.Settled x :=
  let p: Pruning v d := Keep x (Set.singleton value)
  let atMostOne := (cell: Cell d) (keptSet: Set d) (keeping: p.keeps cell = Some keptSet) =>
    let within: keptSet ⊆ Set.singleton value := w held =>
      ((Pruning.keepsIff p cell keptSet w keeping).forward held).right
    let single: (Set.singleton value).size = 1 := byComputing
    let bound: keptSet.size ≤ 1 := arithmetic [Set.sizeSubset (Set.singleton value) keptSet within]
    bound
  match Store.stepShape store p with
    | Inl (_, same, why) =>
      rewrite same then
        match why with
          | Inl unnumbered => Void.impossible (Store.cellOfHas store x has (Store.cellUnnumbered store x unnumbered))
          | Inr (number, n, Inl none) =>
            let cellIs := Store.cellOf store x number n
            match c: store.cells.getOr number Absent with
              | Absent => Void.impossible (Store.cellOfHas store x has (Eq.trans cellIs c))
          | Inr (number, n, Inr (keptSet, before, k, e, old, sameSize)) =>
            let cellIs: store.cell x = Within before := Eq.trans (Store.cellOf store x number n) old
            let (w, held) := Set.memOfNotEmpty keptSet e
            let some := Set.sizePositive keptSet w held
            let bound := atMostOne (store.cells.getOr number Absent) keptSet k
            rewrite cellIs then Eq.cong Some (arithmetic)
    | Inr (Inl (emptied, _)) => Void.impossible (kept emptied)
    | Inr (Inr (_, number, keptSet, n, k, e, wrote)) =>
      let present := Pruning.keepsPresent p (store.cells.getOr number Absent) keptSet k
      let inside := getOrInside store.cells number present
      let cellIs := wroteCellAt store (store.step p).fst number keptSet x wrote inside n
      let (w, held) := Set.memOfNotEmpty keptSet e
      let some := Set.sizePositive keptSet w held
      let bound := atMostOne (store.cells.getOr number Absent) keptSet k
      rewrite cellIs then Eq.cong Some (arithmetic)

--| After prunings that keep one value of a variable, and all succeed, the variable is settled:
--| the pruning settles it, and the rest keep it so.
theorem Store.applyAllKeepingKeep ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d)
    (prunings: List (Pruning v d)) (narrowed after: List v) (x: v) (value: d) (has: store.Has x)
    (listed: Keep x (Set.singleton value) ∈ prunings)
    (ok: (store.applyAllKeeping prunings (narrowed := narrowed)).snd = Ok after):
    (store.applyAllKeeping prunings (narrowed := narrowed)).fst.Settled x :=
  match prunings with
    | [p, ..rest] =>
      let hasNext := (Store.stepHas store p x).backward has
      let settles := (same: p = Keep x (Set.singleton value)) (notEmptied: (store.step p).snd ≠ Emptied) =>
        let now := Store.stepKeepSettles store x value has (rewrite <- same then notEmptied)
        let settledNext: (store.step p).fst.Settled x := rewrite <- same at now then now
        settledNext
      match s: store.step p with
        | (next, Narrowed) =>
          match listed with
            | Inl same =>
              Store.applyAllKeepingKeepsSettled next rest [p.variable, ..narrowed] x (settles same narrowedNotEmptied)
            | Inr later => Store.applyAllKeepingKeep next rest [p.variable, ..narrowed] after x value hasNext later ok
        | (next, Unchanged) =>
          match listed with
            | Inl same => Store.applyAllKeepingKeepsSettled next rest narrowed x (settles same unchangedNotEmptied)
            | Inr later => Store.applyAllKeepingKeep next rest narrowed after x value hasNext later ok

theorem Store.applyAllKeep ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d)
    (prunings: List (Pruning v d)) (narrowed: List v) (x: v) (value: d) (has: store.Has x)
    (listed: Keep x (Set.singleton value) ∈ prunings)
    (applied: store.applyAll prunings = Ok (next, narrowed)):
    next.Settled x :=
  let ran := Store.applyAllKeepingOk store next prunings narrowed applied
  let settled := Store.applyAllKeepingKeep store prunings [] narrowed x value has listed (rewrite ran)
  rewrite ran at settled then settled

-- Propagation's marks

--| `propagate` runs `propagateKeeping` from the store's own mark, and from there each propagator
--| that succeeds hands on to the next store's own mark: a propagator whose prunings write lowers
--| the counters, and one whose prunings don't leaves the store, and so its mark, as they were, and
--| wakes nothing. So the mark `propagateKeeping` carries is always its store's, and its stop on
--| counters that grew is never reached. By `Store.applyAllKeepingOrder`, then the equation of the
--| branch each case takes.
theorem Network.propagateKeepingStep ∀ [auto ordV: Ord v] [auto ordD: Ord d]
    (network: Aoc.Common.Solver.Propagation.Network v d) (agenda: Aoc.Common.Solver.Propagation.Agenda v)
    (store next: Store v d) (key: Nat) (queue: Set Nat)
    (entry: Aoc.Common.Solver.Propagation.Entry v d) (narrowed: List v)
    (wf: Store.WellFormed v d store)
    (popped: agenda.queue.popMin = Some (key, queue))
    (found: network.propagators.get key = Some entry)
    (applied: store.applyAllKeeping (entry.propagator.run store (agenda.changed.getOr key Set.empty))
      = (next, Ok narrowed)):
    network.propagateKeeping agenda store store.mark
      = network.propagateKeeping
        (narrowed.foldLeft { queue, changed = agenda.changed.remove key } (network.wake next))
        next
        next.mark :=
  let order := Store.applyAllKeepingOrder store (entry.propagator.run store (agenda.changed.getOr key Set.empty)) [] wf
  let ordered := rewrite applied at order then order
  match ordered with
    | Inl (same, none) =>
      let nothing: narrowed = [] := none narrowed byComputing
      let sameUnbounded: next.unbounded = store.unbounded := Eq.cong (.unbounded) same
      let sameSize: next.size = store.size := Eq.cong (.size) same
      calc network.propagateKeeping agenda store store.mark
        _ = network.propagateKeeping { queue, changed = agenda.changed.remove key } next store.mark :=
          Aoc.Common.Solver.Propagation.Network.propagateKeeping.eq.alt2.some.alt2.ifFalse.ifTrue.ifFalse.ifTrue network
              agenda store store.mark key queue popped entry found next narrowed applied
              (fewer => arithmetic)
              sameUnbounded
              (smaller => arithmetic)
              (rewrite sameSize then DecEq.refl store.size)
        _ = network.propagateKeeping
            (narrowed.foldLeft { queue, changed = agenda.changed.remove key } (network.wake next))
            next
            next.mark := rewrite nothing, same
    | Inr (Inl fewer) =>
      Aoc.Common.Solver.Propagation.Network.propagateKeeping.eq.alt2.some.alt2.ifTrue network agenda store store.mark
          key queue popped entry found next narrowed applied fewer
    | Inr (Inr (equal, smaller)) =>
      Aoc.Common.Solver.Propagation.Network.propagateKeeping.eq.alt2.some.alt2.ifFalse.ifTrue.ifTrue network agenda
          store store.mark key queue popped entry found next narrowed applied
          (fewer => arithmetic)
          equal
          smaller
