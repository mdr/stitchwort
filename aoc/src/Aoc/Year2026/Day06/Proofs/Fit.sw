--| What `fitPlacement` finds: a placement it gives puts every anchored position where it's anchored,
--| and a placement that does that, with the anchors at two positions or more, is the one it gives.

namespace Aoc.Year2026.Day06.Proofs
import Aoc.Year2026.Day06 (..)
import Aoc.Common (Coords, Position, YDown, coordsExt)
import Aoc.Common.Proofs (manhattanTimes, manhattanZeroOnly, positionExt)
import Std (DecEq, Eq, Exists, Int, List, Nat, Option, Void)

theorem findFound ∀ (xs: List a) (p: a → Bool) (y: a) (found: xs.find p = Some y): y ∈ xs ∧ p y = True := match xs with
  | [x, ..rest] =>
    match holds: p x with
      | True =>
        let same: x = y := Option.someInjective found
        Both (Inl same) (rewrite <- same then holds)
      | False =>
        let (member, yHolds) := findFound rest p y found
        Both (Inr member) yHolds

theorem sameCoordsEq ∀ (coords other: Coords YDown) (same: sameCoords coords other = True): coords = other :=
  let (sameX, sameY) := same.read
  coordsExt coords other sameX.read sameY.read

theorem fitPlacementSound ∀ (anchored: List (Position, Coords YDown)) (orientation: Orientation) (placement: Placement)
    (fitted: fitPlacement anchored orientation = Some placement):
    placement.orientation = orientation
      ∧ 0 < placement.spacing
      ∧ (∀ (pair ∈ anchored) => placement.place pair.fst = pair.snd) :=
  match anchored with
    | [(first, firstAt), ..rest] =>
      match second: rest.find (((position, _)) => position != first) with
        | Some (next, nextAt) =>
          let oriented := orientation.apply first.toCoords
          let spacing := (firstAt.distance nextAt / oriented.distance (orientation.apply next.toCoords)).toInt
          let made: Placement := { orientation, spacing, offset = firstAt - oriented.times spacing }
          match agrees: 0 < spacing
            && [(first, firstAt), ..rest].all (((position, at)) => sameCoords (made.place position) at) with
            | True =>
              let same: made = placement := Option.someInjective fitted
              let (positive, all) := agrees
              rewrite <- same then
                Both byComputing
                  (Both positive (pair member =>
                    match pair with
                      | (position, at) =>
                        sameCoordsEq _ _
                          ((List.allReads [(first, firstAt), ..rest] (((position, at)) =>
                            sameCoords (made.place position) at)).forward all
                            (position, at)
                            member)))

theorem applyMinus ∀ (orientation: Orientation) (coords other: Coords YDown):
    orientation.apply (coords - other) = orientation.apply coords - orientation.apply other :=
  let back: other + (coords - other) = coords := coordsExt _ _ arithmetic arithmetic
  let split := applyPlus orientation other (coords - other)
  let whole: orientation.apply coords = orientation.apply other + orientation.apply (coords - other) :=
    rewrite back at split then split
  coordsExt _ _ (arithmetic [Eq.cong Coords.x whole]) (arithmetic [Eq.cong Coords.y whole])

theorem toCoordsApart ∀ (position other: Position)
    (apart: position ≠ other):
    0 < (position.toCoords - other.toCoords).manhattan :=
  if zero: (position.toCoords - other.toCoords).manhattan = 0 then
    let same := manhattanZeroOnly _ zero
    Void.impossible
      (apart (positionExt position other (arithmetic [Eq.cong Coords.y same]) (arithmetic [Eq.cong Coords.x same])))
  else arithmetic

--| A placement that puts every anchored position where it's anchored, when a later anchor is at
--| another position than the first, is the one `fitPlacement` gives in its orientation.
theorem fitPlacementComplete ∀ (anchored: List (Position, Coords YDown)) (placement: Placement) (first: Position)
    (firstAt: Coords YDown) (rest: List (Position, Coords YDown)) (next: Position) (nextAt: Coords YDown)
    (listed: anchored = [(first, firstAt), ..rest])
    (second: rest.find (((position, _)) => position != first) = Some (next, nextAt))
    (positive: 1 ≤ placement.spacing)
    (fits: ∀ (pair ∈ anchored) => placement.place pair.fst = pair.snd):
    fitPlacement anchored placement.orientation = Some placement :=
  match placement with
    | { orientation, spacing, offset } =>
      let (nextMember, nextOther) := findFound rest _ (next, nextAt) second
      let atFirst: offset + (orientation.apply first.toCoords).times spacing = firstAt :=
        fits (first, firstAt) (rewrite listed then Inl byComputing)
      let atNext: offset + (orientation.apply next.toCoords).times spacing = nextAt :=
        fits (next, nextAt) (rewrite listed then Inr nextMember)
      let apart: next ≠ first := DecEq.soundFalse next first nextOther.read
      let gap := (first.toCoords - next.toCoords).manhattan
      let gapPositive: 0 < gap := toCoordsApart first next (same => apart same.flipped)
      let orientedGap: (orientation.apply first.toCoords).distance (orientation.apply next.toCoords) = gap :=
        Eq.trans
          (Eq.cong Coords.manhattan (applyMinus orientation first.toCoords next.toCoords).flipped)
          (applyManhattan orientation (first.toCoords - next.toCoords))
      let placedGap: firstAt.distance nextAt = gap * spacing.natAbs := calc firstAt.distance nextAt
        _ = ((orientation.apply first.toCoords - orientation.apply next.toCoords).times spacing).manhattan :=
          rewrite <- atFirst, <- atNext then Eq.cong Coords.manhattan (coordsExt _ _ (algebra) (algebra))
        _ = gap * spacing.natAbs :=
          rewrite manhattanTimes _ spacing then Eq.cong (distance => distance * spacing.natAbs) orientedGap
      let spacingEq: (firstAt.distance nextAt
        / (orientation.apply first.toCoords).distance (orientation.apply next.toCoords)).toInt
        = spacing :=
        rewrite placedGap,
            orientedGap,
            (arithmetic: gap * spacing.natAbs = spacing.natAbs * gap + 0),
            Nat.mulAddDivSmall spacing.natAbs gap 0 gapPositive then
          Int.natAbsOfNonneg spacing arithmetic
      let offsetEq: firstAt - (orientation.apply first.toCoords).times spacing = offset :=
        rewrite <- atFirst then coordsExt _ _ (algebra) (algebra)
      let rawSpacing :=
        (firstAt.distance nextAt / (orientation.apply first.toCoords).distance (orientation.apply next.toCoords)).toInt
      let rawMade: Placement :=
        { orientation, spacing = rawSpacing, offset = firstAt - (orientation.apply first.toCoords).times rawSpacing }
      let madeEq: rawMade = { orientation, spacing, offset } := rewrite spacingEq, offsetEq
      let rawPositive: 0 < rawSpacing := rewrite spacingEq then arithmetic
      let agrees: (0 < rawSpacing
        && [(first, firstAt), ..rest].all (((position, at)) => sameCoords (rawMade.place position) at))
        = True :=
        Both rawPositive
          ((List.allReads [(first, firstAt), ..rest] (((position, at)) =>
            sameCoords (rawMade.place position) at)).backward
            (pair member =>
              match pair with
                | (position, at) =>
                  let same: rawMade.place position = at :=
                    rewrite madeEq then fits (position, at) (rewrite listed then member)
                  Both (Eq.cong Coords.x same) (Eq.cong Coords.y same)))
      rewrite listed, second, agrees, madeEq
