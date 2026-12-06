--| The rows below the top: with every row down to one placed, each light's one unplaced neighbour is
--| the light below it, so each row the code makes is the next row of the arrangement.

namespace Aoc.Year2026.Day06.Proofs
import Aoc.Year2026.Day06 (..)
import Aoc.Year2026.Day06.Spec (..)
import Aoc.Common (Position)
import Aoc.Common.Proofs (positionExt)
import Std (Eq, Exists, Fail, Iff, List, Nat, Set, Vec, Void)

--| The lights of one row of an arrangement, left to right.
def rowOf (light: Position → LightId) (side row: Nat): List LightId :=
  (List.rangeFrom side 0).map (column => light { row, column })

--| The lights placed so far: those in the rows down to `row`.
def PlacedDownTo (light: Position → LightId) (side row: Nat) (placed: Set LightId): Prop :=
  ∀ (other: LightId) => other ∈ placed
    ↔ (∃ (position: Position) => position.row ≤ row ∧ position.column < side ∧ light position = other)

theorem nextBelow ∀ (wiring: Wiring) (side: Nat) (light: Position → LightId) (row column: Nat) (placed: Set LightId)
    (arranges: Arranges wiring side light)
    (below: Succ row < side)
    (along: column < side)
    (placedLights: PlacedDownTo light side row placed):
    ((wiring.neighbours (light { row, column })).difference placed).only = Some (light { row = Succ row, column }) :=
  let (injective, _, _) := arranges
  let here: Position := { row, column }
  let next: Position := { row = Succ row, column }
  let hereInside: InSquare side here := Both arithmetic along
  let nextInside: InSquare side next := Both below along
  let neighbours := wiring.neighbours (light here)
  let unplaced := neighbours.difference placed
  let nearNext :=
    (memNeighboursAt wiring side light here (light next) arranges hereInside).backward
      (Witness next
        (Both
          ((memGridNeighbours side here next).backward (Both (Inr (Both byComputing (Inl arithmetic))) nextInside))
          byComputing))
  let nextNotPlaced := (isPlaced: light next ∈ placed) =>
    Exists.elim [goal := Void] ((placedLights (light next)).forward isPlaced) (position found =>
      let (above, columnIn, at) := found
      let same := injective position next (Both arithmetic columnIn) nextInside at
      arithmetic [Eq.cong Position.row same])
  let nextUnplaced: Set.contains placed (light next) = False := match isPlaced: Set.contains placed (light next) with
    | False => byComputing
    | True => Void.impossible (nextNotPlaced isPlaced)
  (Set.onlySome unplaced (light next)).backward
    (List.eqSingletonOfAll _
      (light next)
      (Set.toListDistinct unplaced)
      ((Set.memToList unplaced (light next)).backward
        ((Set.containsDifferenceIff neighbours (light next) placed).backward (Both nearNext nextUnplaced)))
      (other member =>
        let (near, notPlaced) :=
          (Set.containsDifferenceIff neighbours other placed).forward ((Set.memToList unplaced other).forward member)
        Exists.elim ((memNeighboursAt wiring side light here other arranges hereInside).forward near) (position found =>
          let (neighbour, at) := found
          let (adjacent, inside) := (memGridNeighbours side here position).forward neighbour
          let apart := (adjacentSteps here position).forward adjacent
          let (rowIn, columnIn) := inside
          if above: position.row ≤ row then
            let isPlaced: other ∈ placed :=
              (placedLights other).backward (Witness position (Both above (Both columnIn at)))
            Void.impossible (rewrite notPlaced at isPlaced then cases)
          else rewrite <- at, positionExt position next arithmetic arithmetic)))

--| `f` run on each element of a vector listed as `xs.map h`, where on each `f` gives `k`.
theorem vecMapFail ∀ (f: a → {Fail} b) (h: c → a) (k: c → b) (v: Vec a n) (xs: List c)
    (listed: v.toList = xs.map h)
    (each: ∀ (x ∈ xs) => Fail.toResult (() => f (h x)) = Ok (k x)):
    ∃ (w: Vec b n) => Fail.toResult (() => v.map f) = Ok w ∧ w.toList = xs.map k :=
  match v, xs with
    | VNil, [] => Witness VNil (Both byComputing byComputing)
    | VCons first rest, [x, ..more] =>
      let head: first = h x := List.consInjectiveHead listed
      let tail := List.consInjective (h x) rest.toList (more.map h) (rewrite head at listed then listed)
      Exists.elim (vecMapFail f h k rest more tail (y member => each y (Inr member))) (mapped both =>
        let (mappedOk, mappedList) := both
        Witness
          (VCons (k x) mapped)
          (Both
            (rewrite Fail.toResultThen (() => f first) (y => VCons y (rest.map f)),
                head,
                each x (Inl byComputing),
                Fail.toResultThen (() => rest.map f) (ys => VCons (k x) ys),
                mappedOk)
            (rewrite mappedList)))

theorem placedUnion ∀ (light: Position → LightId) (side row: Nat) (placed: Set LightId) (lights: List LightId)
    (placedLights: PlacedDownTo light side row placed)
    (listed: lights = rowOf light side (Succ row)):
    PlacedDownTo light side (Succ row) (placed ∪ lights.toSet) :=
  other =>
    Iff.trans (Set.memUnion placed lights.toSet other) {
      forward = match
        | Inl old => Exists.elim ((placedLights other).forward old) (position found =>
          let (above, columnIn, at) := found
          Witness position (Both arithmetic (Both columnIn at)))
        | Inr new =>
          Exists.elim
            (List.memMapElim
              (column => light { row = Succ row, column })
              other
              (List.rangeFrom side 0)
              (rewrite <- listed then (Set.containsFromListIff lights other).forward new))
            (column found =>
              let (columnIn, at) := found
              Witness { row = Succ row, column }
                (Both arithmetic (Both (arithmetic [List.memRangeFrom column side 0 columnIn]) at))),
      backward = found =>
        Exists.elim found (position both =>
          let (above, columnIn, at) := both
          if old: position.row ≤ row then
            Inl ((placedLights other).backward (Witness position (Both old (Both columnIn at))))
          else
            Inr
              ((Set.containsFromListIff lights other).backward
                (rewrite listed,
                    <- at,
                    positionExt position { row = Succ row, column = position.column } arithmetic byComputing then
                  List.memMap
                    (List.rangeFrom side 0)
                    position.column
                    (List.memRangeFromIntro position.column side 0 arithmetic columnIn)
                    (column => light { row = Succ row, column }))))
    }

theorem rowsBelowFrom ∀ (wiring: Wiring) (side: Nat) (light: Position → LightId) (count row: Nat)
    (above: Row side) (placed: Set LightId)
    (arranges: Arranges wiring side light)
    (ends: row + count + 1 = side)
    (aboveList: above.toList = rowOf light side row)
    (placedLights: PlacedDownTo light side row placed):
    ∃ (rows: Vec (Row side) count) => Fail.toResult (() => rowsBelow wiring above placed count) = Ok rows
      ∧ rows.toList.map Vec.toList = (List.rangeFrom count (Succ row)).map (rowOf light side) :=
  match count with
    | Zero => Witness VNil (Both byComputing byComputing)
    | Succ fewer =>
      let underneath := Wiring.discoverRow.lightBelow wiring placed
      let each: ∀ (column ∈ List.rangeFrom side 0) => Fail.toResult (() => underneath (light { row, column }))
        = Ok (light { row = Succ row, column }) :=
        column member =>
          rewrite nextBelow wiring side light row column placed arranges arithmetic
            (arithmetic [List.memRangeFrom column side 0 member])
            placedLights
      Exists.elim
        (vecMapFail underneath
          (column => light { row, column })
          (column => light { row = Succ row, column })
          above
          (List.rangeFrom side 0)
          aboveList
          each)
        (next both =>
          let (nextOk, nextList) := both
          Exists.elim
            (rowsBelowFrom wiring side light fewer
              (Succ row)
              next
              (placed ∪ next.toSet)
              arranges
              arithmetic
              nextList
              (placedUnion light side row placed next.toList placedLights nextList))
            (rest restBoth =>
              let (restOk, restList) := restBoth
              Witness
                (VCons next rest)
                (Both
                  (rewrite Fail.toResultThen (() => wiring.discoverRow above placed) (row =>
                        VCons row (rowsBelow wiring row (placed ∪ row.toSet) fewer)),
                      nextOk,
                      Fail.toResultThen (() => rowsBelow wiring next (placed ∪ next.toSet) fewer) (rows =>
                        VCons next rows),
                      restOk)
                  (rewrite nextList, restList))))
