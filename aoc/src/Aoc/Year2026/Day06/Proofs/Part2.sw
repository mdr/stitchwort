--| Part 2: the code gives where the one placement that fits the targets puts the light.

namespace Aoc.Year2026.Day06.Proofs
import Aoc.Year2026.Day06 (..)
import Aoc.Year2026.Day06.Spec (..)
import Aoc.Common (Coords, Position, YDown, coordsExt)
import Std (BiMap, DecEq, Eq, Exists, Fail, List, Nat, Option, Result, Void)

--| The code lays out a fitting arrangement turned by some symmetry of the square, and its check passes.
theorem forcedLayout ∀ (wiring: Wiring) (side: Nat) (light: Position → LightId)
    (arranges: Arranges wiring side light)
    (wide: 3 ≤ side):
    ∃ (symmetry: Symmetry) (grid: SquareGrid side) (layout: Layout) => Fail.toResult (() => layOut wiring side)
      = Ok grid
      ∧ Fail.toResult (() => grid.toLayout) = Ok layout
      ∧ layout.fitsWiring wiring side = True
      ∧ (∀ (position: Position) (found: LightId) => layout.get position = Some found
        ↔ InSquare side position ∧ light (symmetry.apply side position) = found) :=
  Exists.elim (cornerFound wiring side light arranges wide) (corner foundBoth =>
    let (found, isVertex, neighbours) := foundBoth
    Exists.elim neighbours (other listed =>
      Exists.elim (orientCorner wiring side light corner other arranges wide isVertex listed) (symmetry oriented =>
        let (atTopLeft, atBelow) := oriented
        let turned := (position: Position) => light (symmetry.apply side position)
        let turnedArranges := arrangesApply wiring side light symmetry arranges
        Exists.elim
          (layOutForced wiring side turned corner turnedArranges wide found atTopLeft atBelow)
          (grid laidOut =>
            let (gridOk, gridRows) := laidOut
            Exists.elim (placeForced wiring side turned grid turnedArranges gridRows) (layout placedBoth =>
              let (placeOk, placedAt, size) := placedBoth
              Witness symmetry
                (Witness grid
                  (Witness layout
                    (Both gridOk
                      (Both placeOk
                        (Both (fitsForced wiring side turned layout turnedArranges placedAt size) placedAt))))))))))

theorem lightOfFits ∀ (wiring: Wiring) (side: Nat) (layout: Layout) (position: Position)
    (fits: Fits wiring side layout)
    (inside: InSquare side position):
    layout.get position = Some (lightOf layout position) :=
  let (filled, _, _) := fits
  Exists.elim
    [goal := layout.get position = Some (lightOf layout position)]
    ((filled position).backward inside)
    (found isAt => rewrite lightOfAt layout position found isAt then isAt)

--| Soundness: an answer from the code is where a valid placement that puts the targets in place, on a
--| layout fitting the wiring, puts the light.
theorem part2Sound ∀ (manual: Manual) (targets: List LightTarget) (light: LightId) (coords: Coords YDown)
    (solved: Fail.toResult (() => solvePart2 manual targets light) = Ok coords):
    ∃ (side: Nat) (layout: Layout) (placement: Placement) => Fits manual.toWiring side layout
      ∧ placement.Valid
      ∧ placement.LandsTargets layout targets
      ∧ (∃ (position: Position) => layout.keyOf light = Some position ∧ placement.place position = coords) :=
  let wiring := manual.toWiring
  Exists.elim
    (solveWiring2Sound wiring targets light coords (rewrite <- solvePart2Wiring manual targets light then solved))
    (square rest =>
      Exists.elim rest (side rest =>
        Exists.elim rest (grid rest =>
          Exists.elim rest (layout steps =>
            let (squareOk, sideMade, placeOk, passes, laidOutOk) := steps
            let (count, wide) := getSquareSound wiring square squareOk
            let fits :=
              checkSound wiring side grid layout
                (rewrite <- sideMade then wide)
                (rewrite <- sideMade then count)
                (toLayoutSound grid layout placeOk)
                passes
            Exists.elim (solveLaidOutSound layout targets light coords laidOutOk) (placement rest =>
              Exists.elim rest (position found =>
                let (placed, member, lightAt, placedAt) := found
                Exists.elim
                  ((List.memFilterMap (fitPlacement (positionTargetsOn layout targets)) placement orientations).forward
                      member)
                  (orientation both =>
                    let (inOrientations, fitted) := both
                    let (sameOrientation, positive, landsPositionTargets) :=
                      fitPlacementSound (positionTargetsOn layout targets) orientation placement fitted
                    let valid: placement.Valid :=
                      Both (rewrite sameOrientation then orientationsWithin orientation inOrientations) arithmetic
                    let landsRight: placement.LandsTargets layout targets := target member =>
                      Exists.elim (placed target member) (targetPosition keyed =>
                        let pairMember := List.memMap targets target member (target =>
                          { position = positionAt layout target.light, at = target.at })
                        Witness targetPosition
                          (Both keyed
                            (rewrite <- positionAtOf layout target.light targetPosition keyed then
                              landsPositionTargets
                                { position = positionAt layout target.light, at = target.at }
                                pairMember)))
                    Witness side
                      (Witness layout
                        (Witness placement
                          (Both fits (Both valid (Both landsRight (Witness position (Both lightAt placedAt))))))))))))))

--| A placement that puts the targets in place with the targets all at one position, or none, isn't
--| the only one: spacing the lights one further apart around that position also does.
theorem anotherPlacement ∀ (layout: Layout) (targets: List LightTarget) (placement: Placement) (center: Position)
    (valid: placement.Valid) (positionTargets: placement.LandsTargets layout targets)
    (together: ∀ (target ∈ targets) => layout.keyOf target.light = Some center):
    ∃ (other: Placement) => other.Valid ∧ other.LandsTargets layout targets ∧ other ≠ placement :=
  match placement with
    | { orientation, spacing, offset } =>
      let (within, positive) := valid
      let other: Placement :=
        { orientation, spacing = spacing + 1, offset = offset - orientation.apply center.toCoords }
      Witness other
        (Both
          (Both within arithmetic)
          (Both
            (target member =>
              Exists.elim (positionTargets target member) (position both =>
                let (keyed, placedAt) := both
                let same: position = center := Option.someInjective (rewrite <- keyed then together target member)
                Witness position (Both keyed (rewrite <- placedAt, same then coordsExt _ _ (algebra) (algebra)))))
            (equal => arithmetic [Eq.cong Placement.spacing equal])))

--| Where the code's layout, a fitting layout turned by `symmetry`, has a light the fitting one has.
theorem codeKey ∀ (wiring: Wiring) (side: Nat) (layout code: Layout) (symmetry: Symmetry)
    (found: LightId) (spot: Position)
    (fits: Fits wiring side layout)
    (codeAt: ∀ (position: Position) (light: LightId) => code.get position = Some light
      ↔ InSquare side position ∧ lightOf layout (symmetry.apply side position) = light)
    (keyed: layout.keyOf found = Some spot):
    code.keyOf found = Some (symmetry.undo side spot) :=
  let (filled, _, _) := fits
  let at := (BiMap.getKeyOf layout spot found).backward keyed
  let inside := (filled spot).forward (Witness found at)
  (BiMap.getKeyOf code (symmetry.undo side spot) found).forward
    ((codeAt (symmetry.undo side spot) found).backward
      (Both
        (undoInSquare symmetry side spot inside)
        (rewrite applyUndo symmetry side spot inside then lightOfAt layout spot found at)))

theorem keyedInSquare ∀ (wiring: Wiring) (side: Nat) (layout: Layout) (found: LightId) (spot: Position)
    (fits: Fits wiring side layout)
    (keyed: layout.keyOf found = Some spot):
    InSquare side spot :=
  let (filled, _, _) := fits
  (filled spot).forward (Witness found ((BiMap.getKeyOf layout spot found).backward keyed))

--| What the targets and the turned layout give together, as the search sees them.
def SearchSetting (wiring: Wiring) (side: Nat) (layout code: Layout) (symmetry: Symmetry)
    (targets: List LightTarget) (placement: Placement):
    Prop :=
  Fits wiring side layout
    ∧ (∀ (position: Position) (light: LightId) => code.get position = Some light
      ↔ InSquare side position ∧ lightOf layout (symmetry.apply side position) = light)
    ∧ placement.Valid
    ∧ placement.LandsTargets layout targets
    ∧ (∀ (other: Placement) => other.Valid → other.LandsTargets layout targets → other = placement)

theorem targetPair ∀ (wiring: Wiring) (side: Nat) (layout code: Layout) (symmetry: Symmetry) (targets: List LightTarget)
    (target: LightTarget) (spot: Position)
    (fits: Fits wiring side layout)
    (codeAt: ∀ (position: Position) (light: LightId) => code.get position = Some light
      ↔ InSquare side position ∧ lightOf layout (symmetry.apply side position) = light)
    (member: target ∈ targets)
    (keyed: layout.keyOf target.light = Some spot):
    { position = symmetry.undo side spot, at = target.at } ∈ positionTargetsOn code targets :=
  rewrite <- positionAtOf code target.light
        (symmetry.undo side spot)
        (codeKey wiring side layout code symmetry target.light spot fits codeAt keyed) then
    List.memMap targets target member (target => { position = positionAt code target.light, at = target.at })

--| The placement turned with the layout lands the code's positions on their targets.
theorem chosenFits ∀ (wiring: Wiring) (side: Nat) (layout code: Layout) (symmetry: Symmetry)
    (targets: List LightTarget) (placement chosen: Placement)
    (setting: SearchSetting wiring side layout code symmetry targets placement)
    (chosenPlace: ∀ (position: Position) => InSquare side position
      → chosen.place position = placement.place (symmetry.apply side position)):
    ∀ (pair ∈ positionTargetsOn code targets) => chosen.place pair.position = pair.at :=
  let (fits, codeAt, _, positionTargets, _) := setting
  pair member =>
    Exists.elim
      (List.memMapElim (target => { position = positionAt code target.light, at = target.at }) pair targets member)
      (target both =>
        Exists.elim (positionTargets target both.left) (spot spotBoth =>
          let (keyed, placedAt) := spotBoth
          let spotInside := keyedInSquare wiring side layout target.light spot fits keyed
          let codeKeyed := codeKey wiring side layout code symmetry target.light spot fits codeAt keyed
          rewrite <- both.right,
              positionAtOf code target.light (symmetry.undo side spot) codeKeyed,
              chosenPlace (symmetry.undo side spot) (undoInSquare symmetry side spot spotInside),
              applyUndo symmetry side spot spotInside then
            placedAt))

--| With exactly one placement, the targets are at two positions or more, so the search finds the
--| turned placement in its orientation.
theorem chosenFound ∀ (wiring: Wiring) (side: Nat) (layout code: Layout) (symmetry: Symmetry)
    (targets: List LightTarget) (placement chosen: Placement)
    (setting: SearchSetting wiring side layout code symmetry targets placement) (chosenValid: chosen.Valid)
    (chosenPlace: ∀ (position: Position) => InSquare side position
      → chosen.place position = placement.place (symmetry.apply side position)):
    fitPlacement (positionTargetsOn code targets) chosen.orientation = Some chosen :=
  let (fits, codeAt, valid, positionTargets, only) := setting
  let landsPositionTargets := chosenFits wiring side layout code symmetry targets placement chosen setting chosenPlace
  let notAlone := (center: Position) (together: ∀ (target ∈ targets) => layout.keyOf target.light = Some center) =>
    Exists.elim (anotherPlacement layout targets placement center valid positionTargets together) (other otherFacts =>
      let (otherValid, otherLands, differs) := otherFacts
      differs (only other otherValid otherLands))
  match listed: positionTargetsOn code targets with
    | [] =>
      Void.impossible
        (notAlone { row = 0, column = 0 } (target member =>
          Exists.elim (positionTargets target member) (spot spotBoth =>
            let pair := targetPair wiring side layout code symmetry targets target spot fits codeAt member spotBoth.left
            Void.impossible (rewrite listed at pair then cases))))
    | [first, ..rest] =>
      match second: rest.find (.position != first.position) with
        | Some next =>
          let made := fitPlacementComplete _ chosen first next rest listed second chosenValid.right landsPositionTargets
          rewrite listed at made then made
        | None =>
          Void.impossible
            (notAlone (symmetry.apply side first.position) (target member =>
              Exists.elim (positionTargets target member) (spot spotBoth =>
                let (keyed, _) := spotBoth
                let spotInside := keyedInSquare wiring side layout target.light spot fits keyed
                let pair := targetPair wiring side layout code symmetry targets target spot fits codeAt member keyed
                let inList: { position = symmetry.undo side spot, at = target.at } ∈ [first, ..rest] :=
                  rewrite listed at pair then pair
                let atFirst: symmetry.undo side spot = first.position := match inList with
                  | Inl same => (Eq.cong PositionTarget.position same).flipped
                  | Inr later =>
                    DecEq.sound
                      (List.findNoneFails rest
                        (.position != first.position)
                        second
                        { position = symmetry.undo side spot, at = target.at }
                        later).read
                rewrite <- atFirst, applyUndo symmetry side spot spotInside then keyed)))

--| Any orientation the search finds a placement in is the turned placement's.
theorem onlyChosen ∀ (wiring: Wiring) (side: Nat) (layout code: Layout) (symmetry: Symmetry)
    (targets: List LightTarget) (placement chosen: Placement)
    (setting: SearchSetting wiring side layout code symmetry targets placement)
    (wide: 2 ≤ side) (chosenValid: chosen.Valid)
    (chosenPlace: ∀ (position: Position) => InSquare side position
      → chosen.place position = placement.place (symmetry.apply side position)) (orientation: Orientation)
    (member: orientation ∈ orientations) (other: Placement)
    (gives: fitPlacement (positionTargetsOn code targets) orientation = Some other):
    orientation = chosen.orientation :=
  let (fits, codeAt, valid, positionTargets, only) := setting
  let (sameOrientation, otherPositive, otherFits) :=
    fitPlacementSound (positionTargetsOn code targets) orientation other gives
  let otherValid: other.Valid := Both (rewrite sameOrientation then orientationsWithin orientation member) arithmetic
  Exists.elim (transferPlacement other symmetry.inverse side) (back backFacts =>
    let (backWithin, backSpacing, backPlace) := backFacts
    let backValid: back.Valid := Both backWithin (rewrite backSpacing then otherValid.right)
    let backLands: back.LandsTargets layout targets := target targetMember =>
      Exists.elim (positionTargets target targetMember) (spot spotBoth =>
        let (keyed, _) := spotBoth
        let spotInside := keyedInSquare wiring side layout target.light spot fits keyed
        Witness spot
          (Both keyed
            (rewrite backPlace spot spotInside, <- undoIsInverse symmetry side spot spotInside then
              otherFits
                { position = symmetry.undo side spot, at = target.at }
                (targetPair wiring side layout code symmetry targets target spot fits codeAt targetMember keyed))))
    let backSame := only back backValid backLands
    let agree := (spot: Position) (spotInside: InSquare side spot) =>
      let applied := applyInSquare symmetry side spot spotInside
      calc other.place spot
        _ = other.place (symmetry.inverse.apply side (symmetry.apply side spot)) :=
          rewrite <- undoIsInverse symmetry side (symmetry.apply side spot) applied,
              undoApply symmetry side spot spotInside
        _ = back.place (symmetry.apply side spot) := (backPlace (symmetry.apply side spot) applied).flipped
        _ = placement.place (symmetry.apply side spot) := rewrite backSame
        _ = chosen.place spot := (chosenPlace spot spotInside).flipped
    let same := placementDetermined other chosen side wide otherValid chosenValid agree
    rewrite <- sameOrientation, same)

theorem squareSideOk ∀ (wiring: Wiring) (side: Nat)
    (count: wiring.vertices.size = side * side)
    (odd: side % 2 = 1)
    (wide: 3 ≤ side):
    Fail.toResult (() => wiring.getSquare.side) = Ok side :=
  Exists.elim (getSquareOk wiring side count odd wide) (square both =>
    let (squareOk, sideEq) := both
    rewrite sideOk wiring square squareOk, sideEq)

--| Correctness: given a layout of the wiring as a square with a middle, and exactly one valid
--| placement that puts the targets in place, the code gives where that placement puts the light.
theorem part2Correct ∀ (manual: Manual) (targets: List LightTarget) (light: LightId) (side: Nat) (layout: Layout)
    (placement: Placement) (position: Position)
    (grid: IsOddGrid manual.toWiring side layout)
    (wide: 3 ≤ side)
    (valid: placement.Valid) (positionTargets: placement.LandsTargets layout targets)
    (only: ∀ (other: Placement) => other.Valid → other.LandsTargets layout targets → other = placement)
    (lightAt: layout.keyOf light = Some position):
    Fail.toResult (() => solvePart2 manual targets light) = Ok (placement.place position) :=
  let wiring := manual.toWiring
  let (fits, odd) := grid
  let arranges := fitsArranges wiring side layout fits
  let sideGiven := squareSideOk wiring side (vertexCount wiring side (lightOf layout) arranges) odd wide
  Exists.elim (forcedLayout wiring side (lightOf layout) arranges wide) (symmetry rest =>
    Exists.elim rest (codeGrid rest =>
      Exists.elim rest (code steps =>
        let (gridOk, placeOk, passes, codeAt) := steps
        let setting: SearchSetting wiring side layout code symmetry targets placement :=
          Both fits (Both codeAt (Both valid (Both positionTargets only)))
        let placedCode: ∀ (target ∈ targets) => ∃ (spot: Position) => code.keyOf target.light = Some spot :=
          target member =>
            Exists.elim (positionTargets target member) (spot both =>
              Witness
                (symmetry.undo side spot)
                (codeKey wiring side layout code symmetry target.light spot fits codeAt both.left))
        Exists.elim (transferPlacement placement symmetry side) (chosen chosenFacts =>
          let (chosenWithin, chosenSpacing, chosenPlace) := chosenFacts
          let chosenValid: chosen.Valid := Both chosenWithin (rewrite chosenSpacing then valid.right)
          let single: orientations.filterMap (fitPlacement (positionTargetsOn code targets)) = [chosen] :=
            List.filterMapOnly orientations
              (fitPlacement (positionTargetsOn code targets))
              chosen.orientation
              chosen
              orientationsDistinct
              (withinOrientations chosen.orientation chosenWithin)
              (chosenFound wiring side layout code symmetry targets placement chosen setting chosenValid chosenPlace)
              (onlyChosen wiring side layout code symmetry targets placement chosen setting arithmetic chosenValid
                  chosenPlace)
          let positionInside := keyedInSquare wiring side layout light position fits lightAt
          let laidOut :=
            solveLaidOutOk code targets light chosen
              (symmetry.undo side position)
              placedCode
              single
              (codeKey wiring side layout code symmetry light position fits codeAt lightAt)
          let steps2 := solveWiring2Steps wiring targets light side codeGrid code sideGiven gridOk placeOk passes
          calc Fail.toResult (() => solvePart2 manual targets light)
            _ = Fail.toResult (() => solveWiring2 wiring targets light) := solvePart2Wiring manual targets light
            _ = Fail.toResult (() => solveLaidOut code targets light) := steps2
            _ = Ok (chosen.place (symmetry.undo side position)) := laidOut
            _ = Ok (placement.place position) :=
              rewrite chosenPlace (symmetry.undo side position) (undoInSquare symmetry side position positionInside),
                  applyUndo symmetry side position positionInside))))

--| Completeness: given a layout of the wiring as a square with a middle, a light of the wiring, and
--| exactly one valid placement that puts the targets in place, the code gives an answer.
theorem part2Complete ∀ (manual: Manual) (targets: List LightTarget) (light: LightId) (side: Nat)
    (layout: Layout) (placement: Placement)
    (grid: IsOddGrid manual.toWiring side layout)
    (wide: 3 ≤ side)
    (valid: placement.Valid) (positionTargets: placement.LandsTargets layout targets)
    (only: ∀ (other: Placement) => other.Valid → other.LandsTargets layout targets → other = placement)
    (isLight: light ∈ manual.toWiring.vertices):
    ∃ (coords: Coords YDown) => Fail.toResult (() => solvePart2 manual targets light) = Ok coords :=
  let ((_, placed, _), _) := grid
  Exists.elim ((placed light).backward isLight) (position lightAt =>
    Witness
      (placement.place position)
      (part2Correct manual targets light side layout placement position grid wide valid positionTargets only lightAt))
