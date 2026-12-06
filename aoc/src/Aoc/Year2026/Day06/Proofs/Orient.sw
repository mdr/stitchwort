--| Orientations as maps of the plane: each is linear and keeps distances, and an orientation after
--| any symmetry of the square is again an orientation.

namespace Aoc.Year2026.Day06.Proofs
import Aoc.Year2026.Day06 (..)
import Aoc.Common (Coords, Position, YDown, coordsExt)
import Aoc.Common.Proofs (coordsTurnedMod, manhattanTurnRight)
import Std (Exists, Int, Nat)
import Aoc.Year2026.Day06.Spec (InSquare)

def swapAxes (coords: Coords YDown): Coords YDown := { x = coords.y, y = coords.x }

def negateX (coords: Coords YDown): Coords YDown := { x = 0 - coords.x, y = coords.y }

def negateY (coords: Coords YDown): Coords YDown := { x = coords.x, y = 0 - coords.y }

theorem turnedPlus ∀ (coords other: Coords YDown) (quarterRotations: Nat):
    (coords + other).turned quarterRotations = coords.turned quarterRotations + other.turned quarterRotations :=
  match quarterRotations with
    | Zero => byComputing
    | Succ fewer =>
      calc (coords + other).turned (Succ fewer)
        _ = (coords.turnRight + other.turnRight).turned fewer :=
          rewrite (coordsExt (coords + other).turnRight (coords.turnRight + other.turnRight) arithmetic arithmetic)
        _ = coords.turned (Succ fewer) + other.turned (Succ fewer) := turnedPlus coords.turnRight other.turnRight fewer

theorem turnedTimes ∀ (coords: Coords YDown) (factor: Int) (quarterRotations: Nat):
    (coords.times factor).turned quarterRotations = (coords.turned quarterRotations).times factor :=
  match quarterRotations with
    | Zero => byComputing
    | Succ fewer =>
      calc (coords.times factor).turned (Succ fewer)
        _ = (coords.turnRight.times factor).turned fewer :=
          rewrite (coordsExt (coords.times factor).turnRight (coords.turnRight.times factor) (algebra) (algebra))
        _ = (coords.turned (Succ fewer)).times factor := turnedTimes coords.turnRight factor fewer

theorem turnedManhattan ∀ (coords: Coords YDown) (quarterRotations: Nat):
    (coords.turned quarterRotations).manhattan = coords.manhattan :=
  match quarterRotations with
    | Zero => byComputing
    | Succ fewer => rewrite turnedManhattan coords.turnRight fewer, manhattanTurnRight coords

theorem applyPlus ∀ (orientation: Orientation) (coords other: Coords YDown):
    orientation.apply (coords + other) = orientation.apply coords + orientation.apply other :=
  match orientation with
    | { mirrored, quarterRotations } =>
      match mirrored with
        | False => turnedPlus coords other quarterRotations
        | True =>
          rewrite (coordsExt (swapAxes (coords + other)) (swapAxes coords + swapAxes other) arithmetic arithmetic) then
            turnedPlus (swapAxes coords) (swapAxes other) quarterRotations

theorem applyTimes ∀ (orientation: Orientation) (coords: Coords YDown) (factor: Int):
    orientation.apply (coords.times factor) = (orientation.apply coords).times factor :=
  match orientation with
    | { mirrored, quarterRotations } =>
      match mirrored with
        | False => turnedTimes coords factor quarterRotations
        | True => turnedTimes (swapAxes coords) factor quarterRotations

theorem applyManhattan ∀ (orientation: Orientation) (coords: Coords YDown):
    (orientation.apply coords).manhattan = coords.manhattan :=
  match orientation with
    | { mirrored, quarterRotations } =>
      match mirrored with
        | False => turnedManhattan coords quarterRotations
        | True => rewrite turnedManhattan (swapAxes coords) quarterRotations then arithmetic

--| An orientation after a map of the plane is again an orientation.
def ThroughOrientation (map: Coords YDown → Coords YDown): Prop :=
  ∀ (orientation: Orientation) => ∃ (other: Orientation) => ∀ (coords: Coords YDown) => other.apply coords
    = orientation.apply (map coords)

theorem throughSwap: ThroughOrientation swapAxes := match
  | { mirrored, quarterRotations } => Witness { mirrored = !mirrored, quarterRotations } (coords =>
    match mirrored, coords with
      | False, { x, y } => byComputing
      | True, { x, y } => byComputing)

theorem throughNegateX: ThroughOrientation negateX := match
  | { mirrored, quarterRotations } =>
    match mirrored with
      | False => Witness { mirrored = True, quarterRotations = Succ quarterRotations } (coords =>
        rewrite (coordsExt (swapAxes coords).turnRight (negateX coords) arithmetic arithmetic))
      | True => Witness { mirrored = False, quarterRotations = 3 + quarterRotations } (coords =>
        rewrite Nat.iterateAdd Coords.turnRight 3 quarterRotations coords,
            (coordsExt coords.turnRight.turnRight.turnRight (swapAxes (negateX coords)) arithmetic arithmetic))

theorem throughNegateY: ThroughOrientation negateY := match
  | { mirrored, quarterRotations } =>
    match mirrored with
      | False => Witness { mirrored = True, quarterRotations = 3 + quarterRotations } (coords =>
        rewrite Nat.iterateAdd Coords.turnRight 3 quarterRotations (swapAxes coords),
            (coordsExt (swapAxes coords).turnRight.turnRight.turnRight (negateY coords) arithmetic arithmetic))
      | True => Witness { mirrored = False, quarterRotations = Succ quarterRotations } (coords =>
        rewrite (coordsExt coords.turnRight (swapAxes (negateY coords)) arithmetic arithmetic))

theorem throughIf ∀ (chosen: Bool) (map: Coords YDown → Coords YDown)
    (through: ThroughOrientation map):
    ThroughOrientation (coords => if chosen then map coords else coords) :=
  match chosen with
    | True => through
    | False => orientation => Witness orientation (coords => byComputing)

theorem throughThen ∀ (first second: Coords YDown → Coords YDown)
    (throughFirst: ThroughOrientation first)
    (throughSecond: ThroughOrientation second):
    ThroughOrientation (coords => second (first coords)) :=
  orientation =>
    Exists.elim (throughSecond orientation) (middle viaSecond =>
      Exists.elim (throughFirst middle) (other viaFirst =>
        Witness other (coords => rewrite viaFirst coords, viaSecond (first coords))))

--| A symmetry of the square without its shift: transposing, then reversing rows, then columns.
def Symmetry.linear (symmetry: Symmetry) (coords: Coords YDown): Coords YDown :=
  let turned := if symmetry.transposed then swapAxes coords else coords
  let rowsDone := if symmetry.rowsReversed then negateY turned else turned
  if symmetry.columnsReversed then negateX rowsDone else rowsDone

--| Where a symmetry of a square of this side moves the origin.
def Symmetry.shift (symmetry: Symmetry) (side: Nat): Coords YDown := {
  x = if symmetry.columnsReversed then side.toInt - 1 else 0,
  y = if symmetry.rowsReversed then side.toInt - 1 else 0
}

theorem applyCoords ∀ (symmetry: Symmetry) (side: Nat) (position: Position)
    (inside: InSquare side position):
    (symmetry.apply side position).toCoords = symmetry.linear position.toCoords + symmetry.shift side :=
  let (rowIn, columnIn) := inside
  match symmetry with
    | { transposed, rowsReversed, columnsReversed } => coordsExt _ _ (cases then arithmetic) (cases then arithmetic)

theorem throughLinear ∀ (symmetry: Symmetry): ThroughOrientation symmetry.linear :=
  throughThen _ _
    (throughThen _ _
      (throughIf symmetry.transposed swapAxes throughSwap)
      (throughIf symmetry.rowsReversed negateY throughNegateY))
    (throughIf symmetry.columnsReversed negateX throughNegateX)

theorem orientationWithin ∀ (orientation: Orientation):
    ∃ (other: Orientation) => other.quarterRotations < fullTurn
      ∧ ∀ (coords: Coords YDown) => other.apply coords = orientation.apply coords :=
  match orientation with
    | { mirrored, quarterRotations } =>
      Witness { mirrored, quarterRotations = quarterRotations % 4 }
        (Both (Nat.modLess quarterRotations 4 arithmetic) (coords =>
          match mirrored with
            | False => (coordsTurnedMod coords quarterRotations).flipped
            | True => (coordsTurnedMod (swapAxes coords) quarterRotations).flipped))

--| A placement after a symmetry of the square is again a placement, with the same spacing.
theorem transferPlacement ∀ (placement: Placement) (symmetry: Symmetry) (side: Nat):
    ∃ (other: Placement) => other.orientation.quarterRotations < fullTurn
      ∧ other.spacing = placement.spacing
      ∧ ∀ (position: Position) => InSquare side position
        → other.place position = placement.place (symmetry.apply side position) :=
  match placement with
    | { orientation, spacing, offset } => Exists.elim (throughLinear symmetry orientation) (through viaSymmetry =>
      Exists.elim (orientationWithin through) (within both =>
        let (quartersIn, same) := both
        Witness {
          orientation = within,
          spacing,
          offset = offset + (orientation.apply (symmetry.shift side)).times spacing
        }
          (Both quartersIn
            (Both byComputing (position inside =>
              let coords := position.toCoords
              calc offset
                + (orientation.apply (symmetry.shift side)).times spacing
                + (within.apply coords).times spacing
                _ = offset
                    + (orientation.apply (symmetry.shift side)).times spacing
                    + (orientation.apply (symmetry.linear coords)).times spacing :=
                  rewrite same coords, viaSymmetry coords
                _ = offset + (orientation.apply (symmetry.linear coords + symmetry.shift side)).times spacing :=
                  rewrite applyPlus orientation (symmetry.linear coords) (symmetry.shift side) then
                    coordsExt _ _ (algebra) (algebra)
                _ = offset + (orientation.apply (symmetry.apply side position).toCoords).times spacing :=
                  rewrite applyCoords symmetry side position inside)))))
