--| A placement is fixed by where it puts the square's positions: two valid placements that agree on
--| a square of side at least 2 are the same.

namespace Aoc.Year2026.Day06.Proofs
import Aoc.Year2026.Day06 (..)
import Aoc.Year2026.Day06.Spec (..)
import Aoc.Common (Coords, Position, YDown, coordsExt)
import Aoc.Common.Proofs (manhattanTimes)
import Std (Eq, Int, Nat, Void)

def unitX: Coords YDown := { x = 1, y = 0 }

def unitY: Coords YDown := { x = 0, y = 1 }

--| An orientation is fixed by where it sends the two unit steps.
theorem orientationFromUnits ∀ (orientation other: Orientation)
    (within: orientation.quarterRotations < fullTurn)
    (otherWithin: other.quarterRotations < fullTurn)
    (sameX: orientation.apply unitX = other.apply unitX)
    (sameY: orientation.apply unitY = other.apply unitY):
    orientation = other :=
  match orientation, other with
    | { mirrored, quarterRotations }, { mirrored = otherMirrored, quarterRotations = otherQuarterRotations } =>
      match quarterRotations, otherQuarterRotations with
        | 0, 0 => cases
        | 0, 1 => cases
        | 0, 2 => cases
        | 0, 3 => cases
        | 1, 0 => cases
        | 1, 1 => cases
        | 1, 2 => cases
        | 1, 3 => cases
        | 2, 0 => cases
        | 2, 1 => cases
        | 2, 2 => cases
        | 2, 3 => cases
        | 3, 0 => cases
        | 3, 1 => cases
        | 3, 2 => cases
        | 3, 3 => cases
        | Succ (Succ (Succ (Succ more))), _ => Void.impossible (arithmetic)
        | _, Succ (Succ (Succ (Succ more))) => Void.impossible (arithmetic)

theorem applyOrigin ∀ (orientation: Orientation): orientation.apply { x = 0, y = 0 } = { x = 0, y = 0 } :=
  let scaled := applyTimes orientation { x = 0, y = 0 } 0
  coordsExt _ _ (arithmetic [Eq.cong Coords.x scaled]) (arithmetic [Eq.cong Coords.y scaled])

--| Where two placements with the same offset and positive spacings send a unit step fixes the step's
--| image and the spacing.
theorem sameStep ∀ (orientation other: Orientation) (spacing otherSpacing: Int) (step: Coords YDown)
    (unit: step.manhattan = 1)
    (positive: 1 ≤ spacing)
    (otherPositive: 1 ≤ otherSpacing)
    (same: (orientation.apply step).times spacing = (other.apply step).times otherSpacing):
    spacing = otherSpacing ∧ orientation.apply step = other.apply step :=
  let sizes := Eq.cong Coords.manhattan same
  let sizesRead: step.manhattan * spacing.natAbs = step.manhattan * otherSpacing.natAbs :=
    rewrite manhattanTimes _ spacing,
        manhattanTimes _ otherSpacing,
        applyManhattan orientation step,
        applyManhattan other step at sizes then
      sizes
  let spacings: spacing = otherSpacing := rewrite unit at sizesRead then arithmetic [sizesRead]
  let sameScaled := rewrite <- spacings at same then same
  Both spacings
    (coordsExt _ _
      (Int.mulCancelLeft spacing _ _ arithmetic (algebra [Eq.cong Coords.x sameScaled]))
      (Int.mulCancelLeft spacing _ _ arithmetic (algebra [Eq.cong Coords.y sameScaled])))

theorem placementDetermined ∀ (placement other: Placement) (side: Nat)
    (wide: 2 ≤ side)
    (valid: placement.Valid) (otherValid: other.Valid)
    (same: ∀ (position: Position) => InSquare side position → placement.place position = other.place position):
    placement = other :=
  match placement, other with
    | { orientation, spacing, offset }, {
        orientation = otherOrientation,
        spacing = otherSpacing,
        offset = otherOffset
      } =>
      let (within, positive) := valid
      let (otherWithin, otherPositive) := otherValid
      let atOrigin := same { row = 0, column = 0 } (Both arithmetic arithmetic)
      let atRight := same { row = 0, column = 1 } (Both arithmetic arithmetic)
      let atDown := same { row = 1, column = 0 } (Both arithmetic arithmetic)
      let origin := applyOrigin orientation
      let otherOrigin := applyOrigin otherOrientation
      let offsets: offset = otherOffset :=
        rewrite origin, otherOrigin at atOrigin then
          coordsExt _ _ (arithmetic [Eq.cong Coords.x atOrigin]) (arithmetic [Eq.cong Coords.y atOrigin])
      let stepRight: (orientation.apply unitX).times spacing = (otherOrientation.apply unitX).times otherSpacing :=
        coordsExt _ _
          (arithmetic [Eq.cong Coords.x atRight, Eq.cong Coords.x offsets])
          (arithmetic [Eq.cong Coords.y atRight, Eq.cong Coords.y offsets])
      let stepDown: (orientation.apply unitY).times spacing = (otherOrientation.apply unitY).times otherSpacing :=
        coordsExt _ _
          (arithmetic [Eq.cong Coords.x atDown, Eq.cong Coords.x offsets])
          (arithmetic [Eq.cong Coords.y atDown, Eq.cong Coords.y offsets])
      let (spacings, imageX) :=
        sameStep orientation otherOrientation spacing otherSpacing unitX byComputing positive otherPositive stepRight
      let (_, imageY) :=
        sameStep orientation otherOrientation spacing otherSpacing unitY byComputing positive otherPositive stepDown
      rewrite orientationFromUnits orientation otherOrientation within otherWithin imageX imageY, spacings, offsets
