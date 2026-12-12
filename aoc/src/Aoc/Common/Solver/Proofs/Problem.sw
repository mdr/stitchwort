--| Facts about a problem's starting store (`ConstraintProblem.store`): it is well formed, has
--| exactly the problem's variables, each at its declared values, and admits exactly the assignments
--| that give the variables declared values; so `Solution` means the same for every index a problem
--| gives. Pins P1, P2 and P6 of docs/reviews/SW-6614-array-solver-statements.md.

namespace Aoc.Common.Solver.Proofs
import Aoc.Common (Assignment, Values)
import Aoc.Common.Solver (..)
import Std (Array, Bool, DecEq, Eq, Graph, List, Map, Nat, Option, Set, Void)

-- Numbering

--| `numberIn` finds a variable that `numbers` maps to a number where `names` has it.
theorem numberInSome ∀ [auto ordV: Ord v] (names: Array v) (numbers: Map v Nat) (variable: v) (number: Nat)
    (got: numbers.get variable = Some number)
    (named: names.get number = Some variable):
    numberIn names numbers variable = Some number :=
  rewrite got, named, DecEq.refl variable

--| The index `indexOf` builds numbers every variable listed.
theorem indexOfCovers ∀ [auto ordV: Ord v] (variables: List v) (x: v)
    (member: x ∈ variables):
    ∃ (number: Nat) => (indexOf variables).number x = Some number :=
  let distinct := variables.unique
  let swap := ((number, variable): (Nat, v)) => (variable, number)
  let pairs := distinct.withIndex.map swap
  let inDistinct: x ∈ distinct := (List.memUnique x variables).backward member
  let (k, found) := List.getOfMem distinct x inDistinct
  let listed: (x, k) ∈ pairs :=
    List.memMap distinct.withIndex (k, x) ((List.memWithIndex distinct k x).backward found) swap
  let (j, last) := Map.lookupLastSome x pairs k listed
  let got: pairs.toMap.get x = Some j := Eq.trans (Map.getFromList x pairs) last
  let (pair, inIndexed, swapped) := List.memMapElim swap (x, j) distinct.withIndex (Map.lookupLastMem x pairs j last)
  match pair with
    | (number, variable) =>
      let sameVariable: variable = x := Eq.cong Pair.fst swapped
      let sameNumber: number = j := Eq.cong Pair.snd swapped
      let indexed: (j, x) ∈ distinct.withIndex := rewrite <- sameVariable, <- sameNumber then inIndexed
      (j, numberInSome distinct.toArray pairs.toMap x j got ((List.memWithIndex distinct j x).forward indexed))

--| The store's index numbers every variable: the problem's own if it does, else the one
--| `indexOf` builds.
theorem ConstraintProblem.numberingCovers ∀ [auto ordV: Ord v] [auto ordD: Ord d]
    (problem: ConstraintProblem v d) (x: v)
    (member: x ∈ problem.variables):
    ∃ (number: Nat) => problem.numbering.number x = Some number :=
  match all: problem.variables.all (variable => (problem.index.number variable).isSome) with
    | True =>
      let numbered :=
        (List.allReads problem.variables (variable => (problem.index.number variable).isSome)).forward all x member
      match nx: problem.index.number x with
        | Some number => (number, byComputing)
    | False => indexOfCovers problem.variables x member

-- Building the cells

--| Every cell other than `Absent` is at a number some variable has.
def NumberedCells [auto ordV: Ord v] [auto ordD: Ord d] (index: Graph.Index v) (cells: Array (Cell d)): Prop :=
  ∀ (number: Nat) (cell: Cell d) => cells.get number = Some cell
    → cell ≠ Absent
    → ∃ (x: v) => index.number x = Some number

theorem placeCellSize ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d) (index: Graph.Index v)
    (cells: Array (Cell d)) (y: v):
    (problem.placeCell index cells y).size = cells.size :=
  match ny: index.number y with
    | Some number => Array.sizeSet cells number (problem.values y).cell
    | None => byComputing

theorem placeSize ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d) (index: Graph.Index v)
    (variables: List v) (cells: Array (Cell d)):
    (variables.foldLeft cells (problem.placeCell index)).size = cells.size :=
  match variables with
    | [] => byComputing
    | [y, ..rest] =>
      Eq.trans (placeSize problem index rest (problem.placeCell index cells y)) (placeCellSize problem index cells y)

theorem placeNumbered ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d) (index: Graph.Index v)
    (variables: List v) (cells: Array (Cell d))
    (numbered: NumberedCells index cells):
    NumberedCells index (variables.foldLeft cells (problem.placeCell index)) :=
  match variables with
    | [] => numbered
    | [y, ..rest] =>
      let placed: NumberedCells index (problem.placeCell index cells y) := match ny: index.number y with
        | Some number => m cell got notAbsent =>
          if same: m = number then (y, rewrite same then ny)
          else
            numbered m cell
              (rewrite Array.getSetOther cells number (problem.values y).cell m same at got then got)
              notAbsent
        | None => numbered
      placeNumbered problem index rest (problem.placeCell index cells y) placed

--| Placing variables other than `x` leaves `x`'s cell as it was.
theorem placeOther ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d) (index: Graph.Index v)
    (variables: List v) (cells: Array (Cell d)) (x: v) (number: Nat)
    (numbered: index.number x = Some number)
    (out: x ∉ variables):
    (variables.foldLeft cells (problem.placeCell index)).getOr number Absent = cells.getOr number Absent :=
  match variables with
    | [] => byComputing
    | [y, ..rest] =>
      let placed: (problem.placeCell index cells y).getOr number Absent = cells.getOr number Absent :=
        match ny: index.number y with
          | Some m =>
            let apart: number ≠ m := same =>
              out (Inl (indexSameNumber index y x number (rewrite same then ny) numbered))
            Array.getOrSetOther cells m (problem.values y).cell number Absent apart
          | None => byComputing
      Eq.trans
        (placeOther problem index rest (problem.placeCell index cells y) x number numbered (later => out (Inr later)))
        placed

--| Placing a list that has `x` gives `x`'s cell its declared values.
theorem placeMember ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d) (index: Graph.Index v)
    (variables: List v) (cells: Array (Cell d)) (x: v) (number: Nat)
    (numbered: index.number x = Some number)
    (inside: number < cells.size)
    (member: x ∈ variables):
    (variables.foldLeft cells (problem.placeCell index)).getOr number Absent = (problem.values x).cell :=
  match variables with
    | [y, ..rest] =>
      let next := problem.placeCell index cells y
      let insideNext: number < next.size := rewrite placeCellSize problem index cells y then inside
      if later: x ∈ rest then placeMember problem index rest next x number numbered insideNext later
      else
        match member with
          | Inl same =>
            let placedHere: next.getOr number Absent = (problem.values x).cell :=
              rewrite same, numbered then Array.getOrSet cells number (problem.values x).cell Absent inside
            Eq.trans (placeOther problem index rest next x number numbered later) placedHere
          | Inr inRest => Void.impossible (later inRest)

-- The starting store

theorem openNotAbsent ∀ [auto ordD: Ord d] (same: (Open: Cell d) = Absent): Void := cases

theorem amongInjective ∀ [auto ordD: Ord d] [a b: Set d] (same: Among a = Among b): a = b := cases

theorem unrestrictedNotAmong ∀ [auto ordD: Ord d] [a: Set d] (same: Unrestricted = Among a): Void := cases

--| A variable's starting cell is never `Absent`, even with no values declared.
theorem Values.cellPresent ∀ [auto ordD: Ord d] (values: Values d): values.cell ≠ Absent := match values with
  | Among candidates => withinNotAbsent
  | Unrestricted => openNotAbsent

theorem ConstraintProblem.storeIndex ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d):
    problem.store.index = problem.numbering :=
  byComputing

--| A variable's starting cell holds its declared values, however often it is listed.
theorem ConstraintProblem.storeCellMember ∀ [auto ordV: Ord v] [auto ordD: Ord d]
    (problem: ConstraintProblem v d) (x: v)
    (member: x ∈ problem.variables):
    problem.store.cell x = (problem.values x).cell :=
  let index := problem.numbering
  let (number, numbered) := problem.numberingCovers x member
  let start: Array (Cell d) := Array.replicate index.size Absent
  let inside: number < start.size := rewrite Array.sizeReplicate index.size Absent then index.below x number numbered
  calc problem.store.cell x
    _ = problem.store.cells.getOr number Absent := Store.cellOf problem.store x number numbered
    _ = (problem.values x).cell := placeMember problem index problem.variables start x number numbered inside member

--| Anything not a variable has no cell, whatever number the index gives it.
theorem ConstraintProblem.storeCellOther ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d) (x: v)
    (out: x ∉ problem.variables):
    problem.store.cell x = Absent :=
  let index := problem.numbering
  let start: Array (Cell d) := Array.replicate index.size Absent
  let numbering := optionCases (index.number x)
  match numbering with
    | Inl none => Store.cellUnnumbered problem.store x none
    | Inr (number, numbered) =>
      calc problem.store.cell x
        _ = problem.store.cells.getOr number Absent := Store.cellOf problem.store x number numbered
        _ = start.getOr number Absent := placeOther problem index problem.variables start x number numbered out
        _ = Absent := Array.getOrReplicate index.size Absent number

--| The starting store has exactly the problem's variables (P6).
theorem ConstraintProblem.storeHas ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d) (x: v):
    problem.store.Has x ↔ x ∈ problem.variables :=
  {
    forward = has =>
      if member: x ∈ problem.variables then member
      else Void.impossible (Store.cellOfHas problem.store x has (problem.storeCellOther x member)),
    backward = member =>
      Store.hasOfCell problem.store x
        (problem.values x).cell
        (problem.storeCellMember x member)
        (Values.cellPresent (problem.values x))
  }

--| The starting store allows a variable exactly its declared values.
theorem ConstraintProblem.storeAllows ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (x: v) (value: d)
    (member: x ∈ problem.variables):
    problem.store.allows x value ↔ ∀ (all: Set d) => problem.values x = Among all → value ∈ all :=
  let cellIs := problem.storeCellMember x member
  match vx: problem.values x with
    | Among candidates => {
      forward = allowed all declared =>
        let held: value ∈ candidates := rewrite Store.allowsCell problem.store x value, cellIs at allowed then allowed
        rewrite <- amongInjective declared then held,
      backward = each => rewrite Store.allowsCell problem.store x value, cellIs then each candidates byComputing
    }
    | Unrestricted => {
      forward = _ all declared => Void.impossible (unrestrictedNotAmong declared),
      backward = _ => rewrite Store.allowsCell problem.store x value, cellIs
    }

theorem pairEq ∀ (a b c e: Nat) (first: a = c) (second: b = e): (a, b) = (c, e) := rewrite first, second

theorem tallyCell ∀ [auto ordD: Ord d] (unbounded size: Nat) (cell: Cell d):
    Cell.tally (unbounded, size) cell = (unbounded + cell.unboundedOf, size + cell.sizeOf) :=
  match cell with
    | Open => pairEq _ _ _ _ byComputing (arithmetic)
    | Within candidates => pairEq _ _ _ _ (arithmetic) byComputing
    | Absent => pairEq _ _ _ _ (arithmetic) (arithmetic)

--| `Cell.tally` over cells adds up their counts.
theorem tallySums ∀ [auto ordD: Ord d] (cells: List (Cell d)) (unbounded size: Nat):
    cells.foldLeft (unbounded, size) Cell.tally
      = (unbounded + cells.sumBy Cell.unboundedOf, size + cells.sumBy Cell.sizeOf) :=
  match cells with
    | [] => pairEq _ _ _ _ (arithmetic) (arithmetic)
    | [cell, ..rest] =>
      calc List.foldLeft [cell, ..rest] (unbounded, size) Cell.tally
        _ = rest.foldLeft (Cell.tally (unbounded, size) cell) Cell.tally := byComputing
        _ = rest.foldLeft (unbounded + cell.unboundedOf, size + cell.sizeOf) Cell.tally :=
          rewrite tallyCell unbounded size cell
        _ = (unbounded + cell.unboundedOf + rest.sumBy Cell.unboundedOf, size + cell.sizeOf + rest.sumBy Cell.sizeOf) :=
          tallySums rest _ _
        _ = (unbounded + List.sumBy [cell, ..rest] Cell.unboundedOf, size + List.sumBy [cell, ..rest] Cell.sizeOf) :=
          rewrite List.sumByCons rest cell Cell.unboundedOf, List.sumByCons rest cell Cell.sizeOf then
            pairEq _ _ _ _ (arithmetic) (arithmetic)

theorem ConstraintProblem.storeCounted ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d):
    problem.store.Counted :=
  let sums := tallySums problem.store.cells.toList 0 0
  rewrite sums then (arithmetic, arithmetic)

--| Every problem's starting store is well formed, whatever its variables and index (P2): a
--| variable listed twice is placed twice in the same cell, one declared `Among ∅` gets an empty
--| `Within` cell, an index that misses a variable is replaced by `indexOf`'s, and numbers that are
--| no variable's keep the `Absent` they start with.
theorem ConstraintProblem.storeWellFormed ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d):
    Store.WellFormed v d problem.store :=
  let index := problem.numbering
  let start: Array (Cell d) := Array.replicate index.size Absent
  let startNumbered: NumberedCells index start := m cell got notAbsent =>
    let isAbsent: cell = Absent := calc cell
      _ = (start.get m).getOrElse Absent := rewrite got
      _ = start.getOr m Absent := (Array.getOrGet start m Absent).flipped
      _ = Absent := Array.getOrReplicate index.size Absent m
    Void.impossible (notAbsent isAbsent)
  {
    sized = Eq.trans (placeSize problem index problem.variables start) (Array.sizeReplicate index.size Absent),
    numbered = placeNumbered problem index problem.variables start startNumbered,
    counted = problem.storeCounted
  }

-- Solutions

--| What a solution is, in the problem's terms only (P1): no store, no index.
theorem ConstraintProblem.solutionIff ∀ [auto ordV: Ord v] [auto ordD: Ord d]
    (problem: ConstraintProblem v d) (a: Assignment v d):
    problem.Solution a
      ↔ (∀ (x: v) => x ∈ problem.variables
        → ∃ (value: d) => a.get x = Some value ∧ ∀ (all: Set d) => problem.values x = Among all → value ∈ all)
        ∧ (∀ (x: v) => x ∉ problem.variables → a.get x = None)
        ∧ ∀ (c: Constraint v d) => c ∈ problem.constraints → c.holds a :=
  iffRefl (problem.Solution a)

--| A solution is an assignment the starting store admits that satisfies every constraint: the
--| definition `Aoc.Common`'s solver gives `Solution`.
theorem ConstraintProblem.solutionStoreIff ∀ [auto ordV: Ord v] [auto ordD: Ord d]
    (problem: ConstraintProblem v d) (a: Assignment v d):
    problem.Solution a ↔ problem.store.Admits a ∧ ∀ (c: Constraint v d) => c ∈ problem.constraints → c.holds a :=
  {
    forward = (each, outside, holds) =>
      (
        (
          x has =>
            let member := (problem.storeHas x).forward has
            let (value, got, declared) := each x member
            (value, got, (problem.storeAllows x value member).backward declared),
          x notHas => outside x (member => notHas ((problem.storeHas x).backward member))
        ),
        holds
      ),
    backward = ((within, without), holds) =>
      (
        x member =>
          let (value, got, allowed) := within x ((problem.storeHas x).backward member)
          (value, got, (problem.storeAllows x value member).forward allowed),
        x out => without x (has => out ((problem.storeHas x).forward has)),
        holds
      )
  }

theorem ConstraintProblem.solutionAdmits ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (a: Assignment v d) (solution: problem.Solution a):
    problem.store.Admits a :=
  ((problem.solutionStoreIff a).forward solution).left
