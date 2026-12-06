--| What `fitPlacement` finds: a placement it gives lands every position on its target,
--| and a placement that does that, with the targets at two positions or more, is the one it gives.

namespace Aoc.Year2026.Day06.Proofs
import Aoc.Year2026.Day06 (..)
import Aoc.Common (Coords, Position, YDown, coordsExt)
import Aoc.Common.Proofs (manhattanTimes, manhattanZeroOnly, positionExt)
import Std (DecEq, Eq, Int, List, Nat, NonEmptyList, Option, Void)

theorem sameCoordsEq ∀ (coords other: Coords YDown) (same: sameCoords coords other = True): coords = other :=
  let (sameX, sameY) := same.read
  coordsExt coords other sameX.read sameY.read

theorem fitPlacementSound ∀ (targets: NonEmptyList PositionTarget) (orientation: Orientation) (placement: Placement)
    (fitted: fitPlacement targets orientation = Some placement):
    placement.orientation = orientation
      ∧ 0 < placement.spacing
      ∧ (∀ (target ∈ targets) => placement.place target.position = target.at) :=
  match targets with
    | [first, ..rest] =>
      let (found, landsAll) := Option.filterEqSome _ _ fitted
      let (positive, all) := landsAll
      Option.mapEqSome _ _ placement found (second _ made =>
        Both
          (rewrite <- made)
          (Both positive (target member =>
            sameCoordsEq _ _ ((List.allReads [first, ..rest] placement.lands).forward all target member))))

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

--| A placement that lands every target, when a later target is at another position than the
--| first, is the one `fitPlacement` gives in its orientation.
theorem fitPlacementComplete ∀ (targets: NonEmptyList PositionTarget) (placement: Placement)
    (first next: PositionTarget) (rest: List PositionTarget)
    (listed: targets = [first, ..rest])
    (second: rest.find (other => other.position != first.position) = Some next)
    (positive: 1 ≤ placement.spacing)
    (fits: ∀ (target ∈ targets) => placement.place target.position = target.at):
    fitPlacement targets placement.orientation = Some placement :=
  match placement with
    | { orientation, spacing, offset } =>
      let (nextOther, nextMember) := List.findSome rest _ next second
      let atFirst: offset + (orientation.apply first.position.toCoords).times spacing = first.at :=
        fits first (rewrite listed then Inl byComputing)
      let atNext: offset + (orientation.apply next.position.toCoords).times spacing = next.at :=
        fits next (rewrite listed then Inr nextMember)
      let apart: next.position ≠ first.position := DecEq.soundFalse next.position first.position nextOther.read
      let gap := (first.position.toCoords - next.position.toCoords).manhattan
      let gapPositive: 0 < gap := toCoordsApart first.position next.position (same => apart same.flipped)
      let orientedGap: (orientation.apply first.position.toCoords).distance (orientation.apply next.position.toCoords)
        = gap :=
        Eq.trans
          (Eq.cong Coords.manhattan (applyMinus orientation first.position.toCoords next.position.toCoords).flipped)
          (applyManhattan orientation (first.position.toCoords - next.position.toCoords))
      let placedGap: first.at.distance next.at = gap * spacing.natAbs := calc first.at.distance next.at
        _ = ((orientation.apply first.position.toCoords - orientation.apply next.position.toCoords).times
              spacing).manhattan :=
          rewrite <- atFirst, <- atNext then Eq.cong Coords.manhattan (coordsExt _ _ (algebra) (algebra))
        _ = gap * spacing.natAbs :=
          rewrite manhattanTimes _ spacing then Eq.cong (distance => distance * spacing.natAbs) orientedGap
      let rawSpacing :=
        (first.at.distance next.at
          / (orientation.apply first.position.toCoords).distance (orientation.apply next.position.toCoords)).toInt
      let spacingEq: rawSpacing = spacing :=
        rewrite placedGap,
            orientedGap,
            (arithmetic: gap * spacing.natAbs = spacing.natAbs * gap + 0),
            Nat.mulAddDivSmall spacing.natAbs gap 0 gapPositive then
          Int.natAbsOfNonneg spacing arithmetic
      let offsetEq: first.at - (orientation.apply first.position.toCoords).times spacing = offset :=
        rewrite <- atFirst then coordsExt _ _ (algebra) (algebra)
      let rawMade: Placement := {
        orientation,
        spacing = rawSpacing,
        offset = first.at - (orientation.apply first.position.toCoords).times rawSpacing
      }
      let madeEq: rawMade = { orientation, spacing, offset } := rewrite spacingEq, offsetEq
      let rawPositive: 0 < rawSpacing := rewrite spacingEq then arithmetic
      let agrees: (0 < rawSpacing && [first, ..rest].all rawMade.lands) = True :=
        Both rawPositive
          ((List.allReads [first, ..rest] rawMade.lands).backward (target member =>
            let same: rawMade.place target.position = target.at :=
              rewrite madeEq then fits target (rewrite listed then member)
            Both (Eq.cong Coords.x same) (Eq.cong Coords.y same)))
      rewrite listed, second, agrees, madeEq
