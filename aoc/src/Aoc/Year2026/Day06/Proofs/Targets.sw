--| The pieces of part 2's search: the positions and targets it reads from the layout, the eight
--| orientations it tries, and a symmetry's inverse.

namespace Aoc.Year2026.Day06.Proofs
import Aoc.Year2026.Day06 (..)
import Aoc.Year2026.Day06.Spec (..)
import Aoc.Common (Position)
import Aoc.Common.Proofs (positionExt)
import Std (Exists, Fail, List, Nat, NonEmptyList, Option, Result, Void)

--| Where a light is in a layout, or the origin if it isn't there.
def positionAt (layout: Layout) (light: LightId): Position := (layout.keyOf light).getOrElse { row = 0, column = 0 }

def positionTargetsOn (layout: Layout) (targets: NonEmptyList LightTarget): NonEmptyList PositionTarget :=
  targets.map (target => { position = positionAt layout target.light, at = target.at })

theorem positionOfOk ∀ (layout: Layout) (light: LightId) (position: Position)
    (isAt: layout.keyOf light = Some position):
    Fail.toResult (() => layout.positionOf light) = Ok position :=
  rewrite Fail.toResultNeed "light ${light.value} isn't in the grid" (layout.keyOf light), isAt

theorem positionAtOf ∀ (layout: Layout) (light: LightId) (position: Position)
    (isAt: layout.keyOf light = Some position):
    positionAt layout light = position :=
  rewrite isAt

theorem tailTargetsOk ∀ (layout: Layout) (targets: List LightTarget)
    (placed: ∀ (target ∈ targets) => ∃ (position: Position) => layout.keyOf target.light = Some position):
    Fail.toResult (() => targets.map (target => { position = layout.positionOf target.light, at = target.at }))
      = Ok (targets.map (target => { position = positionAt layout target.light, at = target.at })) :=
  match targets with
    | [] => byComputing
    | [target, ..rest] => Exists.elim (placed target (Inl byComputing)) (position isAt =>
      rewrite Fail.toResultThen (() => { position = layout.positionOf target.light, at = target.at }) (pair =>
            [pair, ..rest.map (target => { position = layout.positionOf target.light, at = target.at })]),
          Fail.toResultThen (() => layout.positionOf target.light) (found => { position = found, at = target.at }),
          positionOfOk layout target.light position isAt,
          Fail.toResultThen
            (() => rest.map (target => { position = layout.positionOf target.light, at = target.at }))
            (more => [{ position, at = target.at }, ..more]),
          tailTargetsOk layout rest (other member => placed other (Inr member)),
          positionAtOf layout target.light position isAt)

theorem tailTargetsSound ∀ (layout: Layout) (targets: List LightTarget) (positionTargets: List PositionTarget)
    (read: Fail.toResult (() => targets.map (target => { position = layout.positionOf target.light, at = target.at }))
      = Ok positionTargets):
    positionTargets = targets.map (target => { position = positionAt layout target.light, at = target.at })
      ∧ (∀ (target ∈ targets) => ∃ (position: Position) => layout.keyOf target.light = Some position) :=
  match targets with
    | [] => Both (Result.okInjective read).flipped (target member => cases)
    | [target, ..rest] =>
      Fail.thenEqOk
        [t := () => { position = layout.positionOf target.light, at = target.at }]
        [k := pair => [pair, ..rest.map (target => { position = layout.positionOf target.light, at = target.at })]]
        read
        (pair pairOk restOk =>
          Fail.thenEqOk
            [t := () => layout.positionOf target.light]
            [k := found => { position = found, at = target.at }]
            pairOk
            (position positionOk paired =>
              match keyed: layout.keyOf target.light with
                | Some found =>
                  let foundSame: found = position := Result.okInjective positionOk
                  Fail.thenEqOk
                    [t := () => rest.map (target => { position = layout.positionOf target.light, at = target.at })]
                    [k := more => [pair, ..more]]
                    restOk
                    (more moreOk built =>
                      let (moreSame, morePlaced) := tailTargetsSound layout rest more moreOk
                      let pairSame: pair = { position, at = target.at } := (Result.okInjective paired).flipped
                      Both (rewrite <- Result.okInjective built, pairSame, moreSame, <- foundSame) (other member =>
                        match member with
                          | Inl same => rewrite <- same then Witness found keyed
                          | Inr later => morePlaced other later))))

theorem positionTargetsOk ∀ (layout: Layout) (targets: NonEmptyList LightTarget)
    (placed: ∀ (target ∈ targets) => ∃ (position: Position) => layout.keyOf target.light = Some position):
    Fail.toResult (() => targets.map (target => { position = layout.positionOf target.light, at = target.at }))
      = Ok (positionTargetsOn layout targets) :=
  match targets with
    | { head = target, tail = rest } => Exists.elim (placed target (Inl byComputing)) (position isAt =>
      rewrite Fail.toResultThen (() => { position = layout.positionOf target.light, at = target.at }) (first =>
            {
              head = first,
              tail = rest.map (target => { position = layout.positionOf target.light, at = target.at })
            }),
          Fail.toResultThen (() => layout.positionOf target.light) (found => { position = found, at = target.at }),
          positionOfOk layout target.light position isAt,
          Fail.toResultThen
            (() => rest.map (target => { position = layout.positionOf target.light, at = target.at }))
            (more => { head = { position, at = target.at }, tail = more }),
          tailTargetsOk layout rest (other member => placed other (Inr member)),
          positionAtOf layout target.light position isAt)

theorem positionTargetsSound ∀ (layout: Layout)
    (targets: NonEmptyList LightTarget) (positionTargets: NonEmptyList PositionTarget)
    (read: Fail.toResult (() => targets.map (target => { position = layout.positionOf target.light, at = target.at }))
      = Ok positionTargets):
    positionTargets = positionTargetsOn layout targets
      ∧ (∀ (target ∈ targets) => ∃ (position: Position) => layout.keyOf target.light = Some position) :=
  match targets with
    | { head = target, tail = rest } =>
      Fail.thenEqOk
        [t := () => { position = layout.positionOf target.light, at = target.at }]
        [k := first =>
          { head = first, tail = rest.map (target => { position = layout.positionOf target.light, at = target.at }) }]
        read
        (first firstOk restOk =>
          Fail.thenEqOk
            [t := () => layout.positionOf target.light]
            [k := found => { position = found, at = target.at }]
            firstOk
            (position positionOk paired =>
              match keyed: layout.keyOf target.light with
                | Some found =>
                  let foundSame: found = position := Result.okInjective positionOk
                  Fail.thenEqOk
                    [t := () => rest.map (target => { position = layout.positionOf target.light, at = target.at })]
                    [k := more => { head = first, tail = more }]
                    restOk
                    (more moreOk built =>
                      let (moreSame, morePlaced) := tailTargetsSound layout rest more moreOk
                      let firstSame: first = { position, at = target.at } := (Result.okInjective paired).flipped
                      Both (rewrite <- Result.okInjective built, firstSame, moreSame, <- foundSame) (other member =>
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
