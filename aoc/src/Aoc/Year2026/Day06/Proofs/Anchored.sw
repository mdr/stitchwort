--| The pieces of part 2's search: the anchored positions it reads from the layout, the eight
--| orientations it tries, and a symmetry's inverse.

namespace Aoc.Year2026.Day06.Proofs
import Aoc.Year2026.Day06 (..)
import Aoc.Year2026.Day06.Spec (..)
import Aoc.Common (Coords, Position, YDown)
import Aoc.Common.Proofs (positionExt)
import Std (Exists, Fail, List, Nat, Option, Result, Void)

--| Where a light is in a layout, or the origin if it isn't there.
def positionAt (layout: Layout) (light: LightId): Position := (layout.keyOf light).getOrElse { row = 0, column = 0 }

def anchoredOn (layout: Layout) (anchors: List Anchor): List (Position, Coords YDown) :=
  anchors.map (anchor => (positionAt layout anchor.light, anchor.at))

theorem positionOfOk ∀ (layout: Layout) (light: LightId) (position: Position)
    (isAt: layout.keyOf light = Some position):
    Fail.toResult (() => layout.positionOf light) = Ok position :=
  rewrite Fail.toResultNeed "light ${light.value} isn't in the grid" (layout.keyOf light), isAt

theorem positionAtOf ∀ (layout: Layout) (light: LightId) (position: Position)
    (isAt: layout.keyOf light = Some position):
    positionAt layout light = position :=
  rewrite isAt

theorem anchoredOk ∀ (layout: Layout) (anchors: List Anchor)
    (placed: ∀ (anchor ∈ anchors) => ∃ (position: Position) => layout.keyOf anchor.light = Some position):
    Fail.toResult (() => anchors.map (anchor => (layout.positionOf anchor.light, anchor.at)))
      = Ok (anchoredOn layout anchors) :=
  match anchors with
    | [] => byComputing
    | [anchor, ..rest] => Exists.elim (placed anchor (Inl byComputing)) (position isAt =>
      rewrite Fail.toResultThen (() => (layout.positionOf anchor.light, anchor.at)) (pair =>
            [pair, ..rest.map (anchor => (layout.positionOf anchor.light, anchor.at))]),
          Fail.toResultThen (() => layout.positionOf anchor.light) (found => (found, anchor.at)),
          positionOfOk layout anchor.light position isAt,
          Fail.toResultThen (() => rest.map (anchor => (layout.positionOf anchor.light, anchor.at))) (more =>
            [(position, anchor.at), ..more]),
          anchoredOk layout rest (other member => placed other (Inr member)),
          positionAtOf layout anchor.light position isAt)

theorem anchoredSound ∀ (layout: Layout) (anchors: List Anchor) (anchored: List (Position, Coords YDown))
    (read: Fail.toResult (() => anchors.map (anchor => (layout.positionOf anchor.light, anchor.at))) = Ok anchored):
    anchored = anchoredOn layout anchors
      ∧ (∀ (anchor ∈ anchors) => ∃ (position: Position) => layout.keyOf anchor.light = Some position) :=
  match anchors with
    | [] => Both (Result.okInjective read).flipped (anchor member => cases)
    | [anchor, ..rest] =>
      Fail.thenEqOk
        [t := () => (layout.positionOf anchor.light, anchor.at)]
        [k := pair => [pair, ..rest.map (anchor => (layout.positionOf anchor.light, anchor.at))]]
        read
        (pair pairOk restOk =>
          Fail.thenEqOk
            [t := () => layout.positionOf anchor.light]
            [k := found => (found, anchor.at)]
            pairOk
            (position positionOk paired =>
              match keyed: layout.keyOf anchor.light with
                | Some found =>
                  let foundSame: found = position := Result.okInjective positionOk
                  Fail.thenEqOk
                    [t := () => rest.map (anchor => (layout.positionOf anchor.light, anchor.at))]
                    [k := more => [pair, ..more]]
                    restOk
                    (more moreOk built =>
                      let (moreSame, morePlaced) := anchoredSound layout rest more moreOk
                      let pairSame: pair = (position, anchor.at) := (Result.okInjective paired).flipped
                      Both (rewrite <- Result.okInjective built, pairSame, moreSame, <- foundSame) (other member =>
                        match member with
                          | Inl same => rewrite <- same then Witness found keyed
                          | Inr later => morePlaced other later))))

theorem orientationsWithin ∀ (orientation: Orientation)
    (member: orientation ∈ orientations):
    orientation.quarterRotations < fullTurn :=
  (List.allReads orientations (.quarterRotations < fullTurn)).forward byComputing orientation member

theorem withinOrientations ∀ (orientation: Orientation)
    (within: orientation.quarterRotations < fullTurn):
    orientation ∈ orientations :=
  match orientation with
    | { mirrored, quarterRotations } =>
      match mirrored, quarterRotations with
        | False, 0 => Inl byComputing
        | False, 1 => Inr (Inl byComputing)
        | False, 2 => Inr (Inr (Inl byComputing))
        | False, 3 => Inr (Inr (Inr (Inl byComputing)))
        | True, 0 => Inr (Inr (Inr (Inr (Inl byComputing))))
        | True, 1 => Inr (Inr (Inr (Inr (Inr (Inl byComputing)))))
        | True, 2 => Inr (Inr (Inr (Inr (Inr (Inr (Inl byComputing))))))
        | True, 3 => Inr (Inr (Inr (Inr (Inr (Inr (Inr (Inl byComputing)))))))
        | _, Succ (Succ (Succ (Succ more))) => Void.impossible (arithmetic)

theorem orientationsDistinct: List.Distinct orientations := (List.noRepeatsIff orientations).forward byComputing

def Symmetry.inverse (symmetry: Symmetry): Symmetry :=
  if symmetry.transposed then
    { transposed = True, rowsReversed = symmetry.columnsReversed, columnsReversed = symmetry.rowsReversed }
  else symmetry

theorem undoIsInverse ∀ (symmetry: Symmetry) (side: Nat) (position: Position)
    (inside: InSquare side position):
    symmetry.undo side position = symmetry.inverse.apply side position :=
  let (rowIn, columnIn) := inside
  match symmetry with
    | { transposed, rowsReversed, columnsReversed } => positionExt _ _ (cases then arithmetic) (cases then arithmetic)
