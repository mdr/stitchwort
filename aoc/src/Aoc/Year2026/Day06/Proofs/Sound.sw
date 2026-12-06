--| Soundness: when the code's check passes, the layout it built fits the wiring.

namespace Aoc.Year2026.Day06.Proofs
import Aoc.Year2026.Day06 (..)
import Aoc.Year2026.Day06.Spec (..)
import Aoc.Common (Position, cellAt, cells)
import Aoc.Common.Proofs (cellPositionsDistinct, memCells)
import Std (BiMap, DecEq, Exists, Fail, Fin, Iff, List, Nat, Option, Result, Set, UndirectedGraph, Vec, Void)

theorem vecToListGet ∀ (v: Vec a n) (index: Fin n): v.toList.get index.toNat = Some (v.get index) := match v, index with
  | VCons x rest, FZero => byComputing
  | VCons x rest, FSucc later => vecToListGet rest later

theorem vecToListGetBound ∀ (v: Vec a n) (index: Nat) (found: a) (got: v.toList.get index = Some found): index < n :=
  match v, index with
    | VCons x rest, Zero => arithmetic
    | VCons x rest, Succ index => arithmetic [vecToListGetBound rest index found got]

--| The rows a grid is placed from.
def gridRows (grid: Grid side): List (List LightId) := grid.toList.map Vec.toList

theorem cellAtGrid ∀ (grid: Grid side) (row column: Fin side):
    cellAt (gridRows grid) { row = row.toNat, column = column.toNat } = Some ((grid.get row).get column) :=
  rewrite List.getMap grid.toList Vec.toList row.toNat, vecToListGet grid row then vecToListGet (grid.get row) column

theorem cellAtGridInSquare ∀ (grid: Grid side) (position: Position) (found: LightId)
    (got: cellAt (gridRows grid) position = Some found):
    InSquare side position :=
  match position with
    | { row, column } =>
      match rowGot: grid.toList.get row with
        | None => rewrite List.getMap grid.toList Vec.toList row, rowGot at got then cases
        | Some lights =>
          let rowIn := vecToListGetBound grid row lights rowGot
          let columnGot: lights.toList.get column = Some found :=
            rewrite List.getMap grid.toList Vec.toList row, rowGot at got then got
          Both rowIn (vecToListGetBound lights column found columnGot)

theorem cellAtGridFilled ∀ (grid: Grid side) (position: Position)
    (inside: InSquare side position):
    ∃ (found: LightId) => cellAt (gridRows grid) position = Some found :=
  match position with
    | { row, column } =>
      let (rowIn, columnIn) := inside
      let rowIndex := Fin.ofNatLt side row rowIn
      let columnIndex := Fin.ofNatLt side column columnIn
      let fact := cellAtGrid grid rowIndex columnIndex
      Witness
        ((grid.get rowIndex).get columnIndex)
        (rewrite Fin.toNatOfNatLt side row rowIn, Fin.toNatOfNatLt side column columnIn at fact then fact)

theorem gridReachSound ∀ (wiring: Wiring) (reach: Nat)
    (reachOk: Fail.toResult (() => gridReach wiring) = Ok reach):
    wiring.vertices.size = sideFor reach * sideFor reach ∧ 3 ≤ sideFor reach :=
  let count := wiring.vertices.size
  let side := count.sqrt
  match square: side * side != count with
    | False =>
      match even: side % 2 == 0 with
        | False =>
          match one: side == 1 with
            | False =>
              let gives: side / 2 = reach := Result.okInjective reachOk
              let isSquare: side * side = count := DecEq.sound square.read
              let odd: side % 2 ≠ 0 := DecEq.soundFalse _ _ even
              let notOne: side ≠ 1 := DecEq.soundFalse _ _ one
              let sideEq: sideFor reach = side := arithmetic [Nat.divModEq side 2, Nat.modLess side 2 arithmetic, gives]
              Both
                (rewrite sideEq, isSquare)
                (rewrite sideEq then arithmetic [Nat.divModEq side 2, Nat.modLess side 2 arithmetic])

--| A list with no repeats, drawn from a list no longer than it, holds all of that list.
theorem coveredBySameLength ∀ [auto eq: DecEq a] (xs ys: List a)
    (distinct: List.Distinct xs)
    (drawn: xs ⊆ ys)
    (long: ys.length ≤ xs.length) (y: a)
    (member: y ∈ ys):
    y ∈ xs :=
  match listed: xs.contains y with
    | True => (List.memContains xs y).forward listed
    | False =>
      let out := (List.containsReadsFalse xs y).forward listed
      let bigger := List.distinctLength [y, ..xs] ys (Both out distinct) (z inBigger =>
        match inBigger with
          | Inl same => rewrite <- same then member
          | Inr inXs => drawn z inXs)
      Void.impossible (arithmetic [bigger, long])

theorem placeLightsSound ∀ (grid: Grid side) (layout: Layout)
    (placeOk: Fail.toResult (() => placeLights grid) = Ok layout):
    BiMap.fromList (cells (gridRows grid)) = Some layout :=
  let pairs := cells (gridRows grid)
  let built: Option.toResult (BiMap.fromList pairs) "a light is placed twice" = Ok layout :=
    rewrite Fail.toResultNeed "a light is placed twice" pairs.toBiMap, BiMap.toBiMapFromList pairs at placeOk then
      placeOk
  match fromList: BiMap.fromList pairs with | Some made => rewrite Result.okInjective built

--| Where a light is in the placed layout: where it is in the grid.
theorem layoutAt ∀ (grid: Grid side) (layout: Layout) (position: Position) (found: LightId)
    (built: BiMap.fromList (cells (gridRows grid)) = Some layout):
    layout.get position = Some found ↔ cellAt (gridRows grid) position = Some found :=
  Iff.trans
    (BiMap.getFromList (cells (gridRows grid)) layout built position found)
    (memCells (gridRows grid) position found)

--| What the check says about one placed light: its neighbours are the lights placed next to it.
theorem checkedNeighbours ∀ (wiring: Wiring) (side: Nat) (layout: Layout) (position: Position) (light other: LightId)
    (passes: layout.fitsWiring wiring side = True)
    (at: layout.get position = Some light):
    other ∈ wiring.neighbours light ↔ (∃ (next ∈ gridNeighbours side position) => layout.get next = Some other) :=
  let (_, allOk) := passes.read
  let entry :=
    (List.allReads layout.toList _).forward allOk
      (position, light)
      ((BiMap.memToList layout position light).backward at)
  let near := (gridNeighbours side position).filterMap layout.get
  let same: (wiring.neighbours light).toList = near.toSet.toList := entry.read
  Iff.trans
    (Iff.symm (Set.memToList (wiring.neighbours light) other))
    (Iff.trans
      (rewrite same then Set.memToList near.toSet other)
      (Iff.trans
        (Set.containsFromListIff near other)
        (List.memFilterMap layout.get other (gridNeighbours side position))))

--| Every position in a square of side at least 2 has a position next to it.
theorem someAdjacent ∀ (side: Nat) (position: Position)
    (inside: InSquare side position)
    (wide: 2 ≤ side):
    ∃ (next: Position) => Adjacent position next ∧ InSquare side next :=
  let (rowIn, columnIn) := inside
  if top: position.row = 0 then
    Witness { row = 1, column = position.column }
      (Both (Inr (Both byComputing (Inl arithmetic))) (Both arithmetic columnIn))
  else
    Witness { row = position.row - 1, column = position.column }
      (Both (Inr (Both byComputing (Inr arithmetic))) (Both arithmetic columnIn))

--| What a passing check says about the layout the code placed from a grid.
theorem checkSound ∀ (wiring: Wiring) (side: Nat)
    (grid: Grid side) (layout: Layout)
    (wide: 3 ≤ side)
    (count: wiring.vertices.size = side * side)
    (built: BiMap.fromList (cells (gridRows grid)) = Some layout)
    (passes: layout.fitsWiring wiring side = True):
    Fits wiring side layout :=
  let (sizeOk, _) := passes.read
  let pairs := cells (gridRows grid)
  let inside := (position: Position) (light: LightId) (at: layout.get position = Some light) =>
    cellAtGridInSquare grid position light ((layoutAt grid layout position light built).forward at)
  let filledAt := (position: Position) (isInside: InSquare side position) =>
    Exists.elim (cellAtGridFilled grid position isInside) (light got =>
      Witness light ((layoutAt grid layout position light built).backward got))
  let nextTo := (position next: Position) (adjacent: Adjacent position next) (nextInside: InSquare side next) =>
    (memGridNeighbours side position next).backward (Both adjacent nextInside)
  let isVertex := (position: Position) (light: LightId) (at: layout.get position = Some light) =>
    Exists.elim (someAdjacent side position (inside position light at) arithmetic) (next both =>
      let (adjacent, nextInside) := both
      Exists.elim (filledAt next nextInside) (other otherAt =>
        let near :=
          (checkedNeighbours wiring side layout position light other passes at).backward
            (Witness next (Both (nextTo position next adjacent nextInside) otherAt))
        neighbourIsVertex wiring other light (UndirectedGraph.adjacentSymmetric wiring light other near)))
  let pairAt := (position: Position) (light: LightId) (member: (position, light) ∈ pairs) =>
    (BiMap.getFromList pairs layout built position light).backward member
  let keyAt := (position: Position) (listed: position ∈ pairs.map Pair.fst) =>
    Exists.elim
      [goal := layout.get position = Some (lightOf layout position)]
      (List.memMapElim Pair.fst position pairs listed)
      (pair both =>
        match pair with
          | (key, light) =>
            let keyed := pairAt key light both.left
            rewrite <- both.right, lightOfAt layout key light keyed then keyed)
  let sameValues: pairs.map Pair.snd = (pairs.map Pair.fst).map (lightOf layout) :=
    rewrite List.mapMap pairs (lightOf layout) Pair.fst then
      List.mapCongMem pairs Pair.snd (pair => lightOf layout pair.fst) (pair listed =>
        match pair with | (position, light) => (lightOfAt layout position light (pairAt position light listed)).flipped)
  let valuesDistinct: List.Distinct (pairs.map Pair.snd) :=
    rewrite sameValues then
      List.distinctMapOn
        (lightOf layout)
        (pairs.map Pair.fst)
        (cellPositionsDistinct (gridRows grid))
        (position other listed otherListed same =>
          BiMap.getInjective layout position other
            (lightOf layout position)
            (keyAt position listed)
            (rewrite same then keyAt other otherListed))
  let valuesVertices: pairs.map Pair.snd ⊆ wiring.vertices.toList := light listed =>
    Exists.elim (List.memMapElim Pair.snd light pairs listed) (pair both =>
      match pair with
        | (position, found) =>
          (Set.memToList wiring.vertices light).backward
            (rewrite <- both.right then isVertex position found (pairAt position found both.left)))
  let lengths: wiring.vertices.toList.length ≤ (pairs.map Pair.snd).length :=
    arithmetic [
      Set.sizeToList wiring.vertices,
      count,
      sizeOk,
      BiMap.sizeFromList pairs layout built,
      List.lengthMap pairs Pair.snd
    ]
  (
    position =>
      {
        forward = found => Exists.elim found (light at => inside position light at),
        backward = isInside => filledAt position isInside
      },
    light =>
      {
        forward = keyed =>
          Exists.elim keyed (position isKey =>
            isVertex position light ((BiMap.getKeyOf layout position light).backward isKey)),
        backward = vertex =>
          let listed :=
            coveredBySameLength
              (pairs.map Pair.snd)
              wiring.vertices.toList
              valuesDistinct
              valuesVertices
              lengths
              light
              ((Set.memToList wiring.vertices light).backward vertex)
          Exists.elim (List.memMapElim Pair.snd light pairs listed) (pair both =>
            match pair with
              | (position, found) =>
                Witness position
                  ((BiMap.getKeyOf layout position light).forward
                    (rewrite <- both.right then pairAt position found both.left)))
      },
    position other light neighbour at otherAt =>
      {
        forward = near =>
          Exists.elim
            ((checkedNeighbours wiring side layout position light neighbour passes at).forward near)
            (next both =>
              let (member, nextAt) := both
              let same := BiMap.getInjective layout next other neighbour nextAt otherAt
              rewrite <- same then ((memGridNeighbours side position next).forward member).left),
        backward = adjacent =>
          (checkedNeighbours wiring side layout position light neighbour passes at).backward
            (Witness other (Both (nextTo position other adjacent (inside other neighbour otherAt)) otherAt))
      }
  )
