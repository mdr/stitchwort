--| Facts about a problem's starting store (`ConstraintProblem.store`): it is well formed, has
--| exactly the problem's variables, each at its declared values, and admits exactly the assignments
--| that give the variables declared values; so `Solution` means the same for every numbering a problem
--| gives. Pins P1, P2 and P6 of docs/reviews/SW-6614-array-solver-statements.md.

namespace Aoc.Common.Proofs
import Aoc.Common (..)
import Std (Array, Bool, DecEq, Eq, Iff, List, Map, Nat, Numbering, Option, Set, Void)

-- Numbering

--| The store's numbering numbers every variable: the problem's own if it does, else the one
--| `indexOf` builds.
theorem ConstraintProblem.storeNumberingCovers ∀ [auto ordV: Ord v] [auto ordD: Ord d]
    (problem: ConstraintProblem v d) (x: v)
    (member: x ∈ problem.variables):
    ∃ (number: Nat) => problem.storeNumbering.number x = Some number :=
  match all: problem.variables.toList.all (variable => (problem.numbering.number variable).isSome) with
    | True =>
      let numbered :=
        (List.allReads problem.variables.toList (variable => (problem.numbering.number variable).isSome)).forward all x
          ((Set.memToList problem.variables x).backward member)
      match nx: problem.numbering.number x with
        | Some number => (number, byComputing)
    | False => Numbering.ofSetCovers problem.variables x member

-- Building the cells

--| Every cell other than `Absent` is at a number some variable has.
def NumberedCells [auto ordV: Ord v] [auto ordD: Ord d] (numbering: Numbering v) (cells: Array (Cell d)): Prop :=
  ∀ (number: Nat) (cell: Cell d) => cells.get number = Some cell
    → cell ≠ Absent
    → ∃ (x: v) => numbering.number x = Some number

theorem placeCellSize ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d) (numbering: Numbering v)
    (cells: Array (Cell d)) (y: v):
    (problem.placeCell numbering cells y).size = cells.size :=
  match ny: numbering.number y with
    | Some number => Array.sizeSet cells number (problem.values y).cell
    | None => byComputing

theorem placeSize ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d) (numbering: Numbering v)
    (variables: List v) (cells: Array (Cell d)):
    (variables.foldLeft cells (problem.placeCell numbering)).size = cells.size :=
  match variables with
    | [] => byComputing
    | [y, ..rest] =>
      Eq.trans
        (placeSize problem numbering rest (problem.placeCell numbering cells y))
        (placeCellSize problem numbering cells y)

theorem placeNumbered ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d) (numbering: Numbering v)
    (variables: List v) (cells: Array (Cell d))
    (numbered: NumberedCells numbering cells):
    NumberedCells numbering (variables.foldLeft cells (problem.placeCell numbering)) :=
  match variables with
    | [] => numbered
    | [y, ..rest] =>
      let placed: NumberedCells numbering (problem.placeCell numbering cells y) := match ny: numbering.number y with
        | Some number => m cell got notAbsent =>
          if same: m = number then (y, rewrite same then ny)
          else
            numbered m cell
              (rewrite Array.getSetOther cells number (problem.values y).cell m same at got then got)
              notAbsent
        | None => numbered
      placeNumbered problem numbering rest (problem.placeCell numbering cells y) placed

--| Placing variables other than `x` leaves `x`'s cell as it was.
theorem placeOther ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d) (numbering: Numbering v)
    (variables: List v) (cells: Array (Cell d)) (x: v) (number: Nat)
    (numbered: numbering.number x = Some number)
    (out: x ∉ variables):
    (variables.foldLeft cells (problem.placeCell numbering)).getOr number Absent = cells.getOr number Absent :=
  match variables with
    | [] => byComputing
    | [y, ..rest] =>
      let placed: (problem.placeCell numbering cells y).getOr number Absent = cells.getOr number Absent :=
        match ny: numbering.number y with
          | Some m =>
            let apart: number ≠ m := same => out (Inl (Numbering.distinct numbering (rewrite same then ny) numbered))
            Array.getOrSetOther cells m (problem.values y).cell number Absent apart
          | None => byComputing
      Eq.trans
        (placeOther problem numbering rest (problem.placeCell numbering cells y) x number numbered (later =>
          out (Inr later)))
        placed

--| Placing a list that has `x` gives `x`'s cell its declared values.
theorem placeMember ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d) (numbering: Numbering v)
    (variables: List v) (cells: Array (Cell d)) (x: v) (number: Nat)
    (numbered: numbering.number x = Some number)
    (inside: number < cells.size)
    (member: x ∈ variables):
    (variables.foldLeft cells (problem.placeCell numbering)).getOr number Absent = (problem.values x).cell :=
  match variables with
    | [y, ..rest] =>
      let next := problem.placeCell numbering cells y
      let insideNext: number < next.size := rewrite placeCellSize problem numbering cells y then inside
      if later: x ∈ rest then placeMember problem numbering rest next x number numbered insideNext later
      else
        match member with
          | Inl same =>
            let placedHere: next.getOr number Absent = (problem.values x).cell :=
              rewrite same, numbered then Array.getOrSet cells number (problem.values x).cell Absent inside
            Eq.trans (placeOther problem numbering rest next x number numbered later) placedHere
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
    problem.store.numbering = problem.storeNumbering :=
  byComputing

--| A variable's starting cell holds its declared values, however often it is listed.
theorem ConstraintProblem.storeCellMember ∀ [auto ordV: Ord v] [auto ordD: Ord d]
    (problem: ConstraintProblem v d) (x: v)
    (member: x ∈ problem.variables):
    problem.store.cell x = (problem.values x).cell :=
  let numbering := problem.storeNumbering
  let (number, numbered) := problem.storeNumberingCovers x member
  let start: Array (Cell d) := Array.replicate numbering.size Absent
  let inside: number < start.size :=
    rewrite Array.sizeReplicate numbering.size Absent then numbering.below x number numbered
  calc problem.store.cell x
    _ = problem.store.cells.getOr number Absent := Store.cellOf problem.store x number numbered
    _ = (problem.values x).cell :=
      placeMember problem numbering problem.variables.toList start x number numbered inside
        ((Set.memToList problem.variables x).backward member)

--| Anything not a variable has no cell, whatever number the numbering gives it.
theorem ConstraintProblem.storeCellOther ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d) (x: v)
    (out: x ∉ problem.variables):
    problem.store.cell x = Absent :=
  let numbering := problem.storeNumbering
  let start: Array (Cell d) := Array.replicate numbering.size Absent
  let outcome := optionCases (numbering.number x)
  match outcome with
    | Inl none => Store.cellUnnumbered problem.store x none
    | Inr (number, numbered) =>
      calc problem.store.cell x
        _ = problem.store.cells.getOr number Absent := Store.cellOf problem.store x number numbered
        _ = start.getOr number Absent :=
          placeOther problem numbering problem.variables.toList start x number numbered (listed =>
            out ((Set.memToList problem.variables x).forward listed))
        _ = Absent := Array.getOrReplicate numbering.size Absent number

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

--| Every problem's starting store is well formed, whatever its variables and numbering (P2): a
--| variable listed twice is placed twice in the same cell, one declared `Among ∅` gets an empty
--| `Within` cell, a numbering that misses a variable is replaced by `indexOf`'s, and numbers that are
--| no variable's keep the `Absent` they start with.
theorem ConstraintProblem.storeWellFormed ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d):
    Store.WellFormed v d problem.store :=
  let numbering := problem.storeNumbering
  let start: Array (Cell d) := Array.replicate numbering.size Absent
  let startNumbered: NumberedCells numbering start := m cell got notAbsent =>
    let isAbsent: cell = Absent := calc cell
      _ = (start.get m).getOrElse Absent := rewrite got
      _ = start.getOr m Absent := (Array.getOrGet start m Absent).flipped
      _ = Absent := Array.getOrReplicate numbering.size Absent m
    Void.impossible (notAbsent isAbsent)
  {
    sized = Eq.trans
      (placeSize problem numbering problem.variables.toList start)
      (Array.sizeReplicate numbering.size Absent),
    numbered = placeNumbered problem numbering problem.variables.toList start startNumbered,
    counted = problem.storeCounted
  }

-- Solutions

--| What a solution is, in the problem's terms only (P1): no store, no numbering.
theorem ConstraintProblem.solutionIff ∀ [auto ordV: Ord v] [auto ordD: Ord d]
    (problem: ConstraintProblem v d) (a: Assignment v d):
    problem.Solution a
      ↔ (∀ (x: v) => x ∈ problem.variables
        → ∃ (value: d) => a.get x = Some value ∧ ∀ (all: Set d) => problem.values x = Among all → value ∈ all)
        ∧ (∀ (x: v) => x ∉ problem.variables → a.get x = None)
        ∧ ∀ (c: Constraint v d) => c ∈ problem.constraints → c.holds a :=
  Iff.refl (problem.Solution a)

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
