--| The check at the end: placing a grid's lights, and whether the layout fits the wiring. On the
--| arrangement's rows both pass, and when they pass, the layout fits.

namespace Aoc.Year2026.Day06.Proofs
import Aoc.Year2026.Day06 (..)
import Aoc.Year2026.Day06.Spec (..)
import Aoc.Common (Position, cellAt, cells)
import Aoc.Common.Proofs (cellPositionsDistinct, memCells)
import Std (BiMap, DecEq, Exists, Fail, Iff, List, Nat, Option, Set, Vec, Void)

theorem getMapRangeFrom ∀ (f: Nat → b) (count start index: Nat):
    ((List.rangeFrom count start).map f).get index = (if index < count then Some (f (start + index)) else None) :=
  match count, index with
    | Zero, _ => cases
    | Succ fewer, Zero => rewrite (arithmetic: start + 0 = start)
    | Succ fewer, Succ index =>
      rewrite getMapRangeFrom f fewer (Succ start) index, (arithmetic: Succ start + index = start + Succ index) then
        cases

--| The arrangement's rows, top to bottom.
def arrangedRows (light: Position → LightId) (side: Nat): List (List LightId) :=
  (List.rangeFrom side 0).map (rowOf light side)

theorem cellAtArranged ∀ (light: Position → LightId) (side: Nat) (position: Position) (found: LightId):
    cellAt (arrangedRows light side) position = Some found ↔ InSquare side position ∧ light position = found :=
  match position with
    | { row, column } =>
      rewrite getMapRangeFrom (rowOf light side) side 0 row then
        match rowIn: row < side with
          | True =>
            rewrite getMapRangeFrom (column => light { row, column }) side 0 column then
              match columnIn: column < side with
                | True => {
                  forward = same => Both (Both rowIn columnIn) (Option.someInjective same),
                  backward = both => rewrite both.right
                }
                | False => { forward = cases, backward = both => cases }
          | False => { forward = cases, backward = both => cases }

theorem lengthArrangedCells ∀ (light: Position → LightId) (side: Nat):
    (cells (arrangedRows light side)).length = side * side :=
  let rows := arrangedRows light side
  calc (cells rows).length
    _ = rows.gridCells.length := List.lengthMap rows.gridCells _
    _ = rows.withIndex.length * side := List.lengthFlatMapConst rows.withIndex _ side (pair member =>
      match pair with
        | (row, cells) =>
          let isRow := List.memOfGet rows row cells ((List.memWithIndex rows row cells).forward member)
          Exists.elim (List.memMapElim (rowOf light side) cells (List.rangeFrom side 0) isRow) (index both =>
            rewrite List.lengthMap, List.lengthWithIndex, <- both.right, List.lengthMap, List.lengthRangeFrom))
    _ = side * side := rewrite List.lengthWithIndex, List.lengthMap, List.lengthRangeFrom

theorem memArrangedCells ∀ (light: Position → LightId) (side: Nat) (position: Position) (found: LightId):
    (position, found) ∈ cells (arrangedRows light side) ↔ InSquare side position ∧ light position = found :=
  Iff.trans (memCells (arrangedRows light side) position found) (cellAtArranged light side position found)

--| No light is in two of the arrangement's cells.
theorem arrangedValuesDistinct ∀ (light: Position → LightId) (side: Nat)
    (injective: ∀ (position other: Position) => InSquare side position
      → InSquare side other
      → light position = light other
      → position = other):
    List.Distinct ((cells (arrangedRows light side)).map Pair.snd) :=
  let pairs := cells (arrangedRows light side)
  let member := memArrangedCells light side
  let keyInside := (position: Position) (listed: position ∈ pairs.map Pair.fst) =>
    Exists.elim (List.memMapElim Pair.fst position pairs listed) (pair both =>
      match pair with | (key, found) => rewrite <- both.right then ((member key found).forward both.left).left)
  let sameValues: pairs.map Pair.snd = (pairs.map Pair.fst).map light :=
    rewrite List.mapMap pairs light Pair.fst then
      List.mapCongMem pairs Pair.snd (pair => light pair.fst) (pair listed =>
        match pair with | (position, found) => ((member position found).forward listed).right.flipped)
  rewrite sameValues then
    List.distinctMapOn light
      (pairs.map Pair.fst)
      (cellPositionsDistinct (arrangedRows light side))
      (position other listed otherListed same =>
        injective position other (keyInside position listed) (keyInside other otherListed) same)

--| Placing the arrangement's rows gives a layout with each light at its position, and nothing else.
theorem placeForced ∀ (wiring: Wiring) (side: Nat) (light: Position → LightId)
    (grid: Grid side)
    (arranges: Arranges wiring side light)
    (rows: grid.toList.map Vec.toList = arrangedRows light side):
    ∃ (layout: Layout) => Fail.toResult (() => placeLights grid) = Ok layout
      ∧ (∀ (position: Position) (found: LightId) => layout.get position = Some found
        ↔ InSquare side position ∧ light position = found)
      ∧ layout.size = side * side :=
  let (injective, _, _) := arranges
  let pairs := cells (arrangedRows light side)
  let member := memArrangedCells light side
  let keysDistinct := cellPositionsDistinct (arrangedRows light side)
  let valuesDistinct := arrangedValuesDistinct light side injective
  match built: BiMap.fromList pairs with
    | None =>
      match (BiMap.fromListNone pairs).forward built with
        | Inl repeated => Void.impossible (repeated keysDistinct)
        | Inr repeated => Void.impossible (repeated valuesDistinct)
    | Some layout =>
      Witness layout
        (Both
          (rewrite rows, BiMap.toBiMapFromList pairs, built)
          (Both
            (position found => Iff.trans (BiMap.getFromList pairs layout built position found) (member position found))
            (rewrite BiMap.sizeFromList pairs layout built then lengthArrangedCells light side)))

--| A layout with exactly the arrangement's lights in place passes the check.
theorem fitsForced ∀ (wiring: Wiring) (side: Nat) (light: Position → LightId) (layout: Layout)
    (arranges: Arranges wiring side light)
    (placed: ∀ (position: Position) (found: LightId) => layout.get position = Some found
      ↔ InSquare side position ∧ light position = found)
    (size: layout.size = side * side):
    layout.fitsWiring wiring side = True :=
  Both size
    ((List.allReads layout.toList _).backward (pair listed =>
      match pair with
        | (position, found) =>
          let (inside, at) := (placed position found).forward ((BiMap.memToList layout position found).forward listed)
          let same: wiring.neighbours found = ((gridNeighbours side position).filterMap layout.get).toSet :=
            let around := (other: LightId) => memNeighboursAt wiring side light position other arranges inside
            Set.extIff _ _ (other =>
              {
                forward = isNear =>
                  Exists.elim ((around other).forward (rewrite at then isNear)) (next both =>
                    let (member, nextAt) := both
                    let nextInside := ((memGridNeighbours side position next).forward member).right
                    (Set.containsFromListIff _ other).backward
                      ((List.memFilterMap layout.get other (gridNeighbours side position)).backward
                        (Witness next (Both member ((placed next other).backward (Both nextInside nextAt)))))),
                backward = listed =>
                  rewrite <- at then
                    (around other).backward
                      (Exists.elim
                        ((List.memFilterMap layout.get other (gridNeighbours side position)).forward
                          ((Set.containsFromListIff _ other).forward listed))
                        (next both =>
                          let (member, nextAt) := both
                          Witness next (Both member ((placed next other).forward nextAt).right)))
              })
          rewrite same then DecEq.refl _))
