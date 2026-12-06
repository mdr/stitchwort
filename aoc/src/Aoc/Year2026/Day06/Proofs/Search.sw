--| Part 2's run in two halves: laying out and checking the grid, as part 1 does, then the search for
--| the one orientation that fits the targets.

namespace Aoc.Year2026.Day06.Proofs
import Aoc.Year2026.Day06 (..)
import Aoc.Year2026.Day06.Spec (..)
import Aoc.Common (Coords, Position, YDown)
import Std (Exists, Fail, List, NonEmptyList, Option, Result)

--| `solvePart2` after the grid is laid out and checked.
def solveLaidOut (layout: Layout) (targets: NonEmptyList LightTarget) (light: LightId): {Fail} Coords YDown :=
  let positionTargets := targets.map (target => { position = layout.positionOf target.light, at = target.at })
  let placement :=
    orientations.filterMap (fitPlacement positionTargets)
      |> .only
      |> .orFail "no single orientation puts the lights at their targets"
  placement.place (layout.positionOf light)

--| `solvePart2` from the wiring on.
def solveWiring2 (wiring: Wiring) (targets: NonEmptyList LightTarget) (light: LightId): {Fail} Coords YDown :=
  let side := wiring.getSquare.side
  let grid := layOut wiring side
  let layout := grid.toLayout
  layout.checkFits wiring side
  solveLaidOut layout targets light

theorem solvePart2Wiring ∀ (manual: Manual) (targets: NonEmptyList LightTarget) (light: LightId):
    Fail.toResult (() => solvePart2 manual targets light)
      = Fail.toResult (() => solveWiring2 manual.toWiring targets light) :=
  byComputing

theorem sideOk ∀ (wiring: Wiring) (square: Square)
    (squareOk: Fail.toResult (() => wiring.getSquare) = Ok square):
    Fail.toResult (() => wiring.getSquare.side) = Ok square.side :=
  rewrite Fail.toResultThen (() => wiring.getSquare) .side, squareOk

theorem solveWiring2Steps ∀ (wiring: Wiring) (targets: NonEmptyList LightTarget) (light: LightId) (side: Nat)
    (grid: SquareGrid side) (layout: Layout)
    (sideGiven: Fail.toResult (() => wiring.getSquare.side) = Ok side)
    (gridOk: Fail.toResult (() => layOut wiring side) = Ok grid)
    (placeOk: Fail.toResult (() => grid.toLayout) = Ok layout)
    (passes: layout.fitsWiring wiring side = True):
    Fail.toResult (() => solveWiring2 wiring targets light) = Fail.toResult (() => solveLaidOut layout targets light) :=
  rewrite Fail.toResultThen (() => wiring.getSquare.side) (side =>
        let laid := layOut wiring side
        let made := laid.toLayout
        made.checkFits wiring side
        solveLaidOut made targets light),
      sideGiven,
      Fail.toResultThen (() => layOut wiring side) (laid =>
        let made := laid.toLayout
        made.checkFits wiring side
        solveLaidOut made targets light),
      gridOk,
      Fail.toResultThen (() => grid.toLayout) (placed =>
        placed.checkFits wiring side
        solveLaidOut placed targets light),
      placeOk,
      Fail.toResultThen (() => layout.checkFits wiring side) (_ => solveLaidOut layout targets light),
      passes

theorem solveWiring2Sound ∀ (wiring: Wiring) (targets: NonEmptyList LightTarget) (light: LightId) (coords: Coords YDown)
    (solved: Fail.toResult (() => solveWiring2 wiring targets light) = Ok coords):
    ∃ (square: Square) (side: Nat) (grid: SquareGrid side) (layout: Layout) => Fail.toResult (() => wiring.getSquare)
      = Ok square
      ∧ square.side = side
      ∧ Fail.toResult (() => grid.toLayout) = Ok layout
      ∧ layout.fitsWiring wiring side = True
      ∧ Fail.toResult (() => solveLaidOut layout targets light) = Ok coords :=
  Fail.thenEqOk
    [t := () => wiring.getSquare.side]
    [k := side =>
      let laid := layOut wiring side
      let made := laid.toLayout
      made.checkFits wiring side
      solveLaidOut made targets light]
    solved
    (side sideGiven afterSide =>
      Fail.thenEqOk [t := () => wiring.getSquare] [k := .side] sideGiven (square squareOk sideMade =>
        Fail.thenEqOk
          [t := () => layOut wiring side]
          [k := laid =>
            let made := laid.toLayout
            made.checkFits wiring side
            solveLaidOut made targets light]
          afterSide
          (grid gridOk afterGrid =>
            Fail.thenEqOk
              [t := () => grid.toLayout]
              [k := placed =>
                placed.checkFits wiring side
                solveLaidOut placed targets light]
              afterGrid
              (layout placeOk afterLayout =>
                Fail.thenEqOk
                  [t := () => layout.checkFits wiring side]
                  [k := _ => solveLaidOut layout targets light]
                  afterLayout
                  (_ checked rest =>
                    match passes: layout.fitsWiring wiring side with
                      | True =>
                        Witness square
                          (Witness side
                            (Witness grid
                              (Witness layout
                                (Both squareOk
                                  (Both (Result.okInjective sideMade) (Both placeOk (Both passes rest))))))))))))

theorem solveLaidOutOk ∀ (layout: Layout) (targets: NonEmptyList LightTarget) (light: LightId)
    (placement: Placement) (position: Position)
    (placed: ∀ (target ∈ targets) => ∃ (position: Position) => layout.keyOf target.light = Some position)
    (chosen: orientations.filterMap (fitPlacement (positionTargetsOn layout targets)) = [placement])
    (lightAt: layout.keyOf light = Some position):
    Fail.toResult (() => solveLaidOut layout targets light) = Ok (placement.place position) :=
  let message := "no single orientation puts the lights at their targets"
  rewrite Fail.toResultThen
        (() => targets.map (target => { position = layout.positionOf target.light, at = target.at }))
        (positionTargets =>
          let picked := orientations.filterMap (fitPlacement positionTargets) |> .only |> .orFail message
          picked.place (layout.positionOf light)),
      positionTargetsOk layout targets placed,
      Fail.toResultThen
        (() => orientations.filterMap (fitPlacement (positionTargetsOn layout targets)) |> .only |> .orFail message)
        (.place (layout.positionOf light)),
      Fail.toResultNeed message (orientations.filterMap (fitPlacement (positionTargetsOn layout targets))).only,
      chosen,
      Fail.toResultThen (() => layout.positionOf light) (found => placement.place found),
      positionOfOk layout light position lightAt

theorem solveLaidOutSound ∀ (layout: Layout) (targets: NonEmptyList LightTarget) (light: LightId) (coords: Coords YDown)
    (solved: Fail.toResult (() => solveLaidOut layout targets light) = Ok coords):
    ∃ (placement: Placement) (position: Position) => (∀ (target ∈ targets) => ∃ (position: Position) => layout.keyOf
        target.light
      = Some position)
      ∧ placement ∈ orientations.filterMap (fitPlacement (positionTargetsOn layout targets))
      ∧ layout.keyOf light = Some position
      ∧ placement.place position = coords :=
  let message := "no single orientation puts the lights at their targets"
  Fail.thenEqOk
    [t := () => targets.map (target => { position = layout.positionOf target.light, at = target.at })]
    [k := positionTargets =>
      let placement := orientations.filterMap (fitPlacement positionTargets) |> .only |> .orFail message
      placement.place (layout.positionOf light)]
    solved
    (positionTargets positionTargetsRead afterPositionTargets =>
      let (positionTargetsSame, placed) := positionTargetsSound layout targets positionTargets positionTargetsRead
      Fail.thenEqOk
        [t := () => orientations.filterMap (fitPlacement positionTargets) |> .only |> .orFail message]
        [k := (.place (layout.positionOf light))]
        afterPositionTargets
        (placement chosenOk afterChosen =>
          match only: (orientations.filterMap (fitPlacement positionTargets)).only with
            | Some found =>
              let foundSame: found = placement := Result.okInjective chosenOk
              let member: placement ∈ orientations.filterMap (fitPlacement (positionTargetsOn layout targets)) :=
                rewrite <- positionTargetsSame, (List.onlySome _ found).forward only, foundSame then Inl byComputing
              Fail.thenEqOk
                [t := () => layout.positionOf light]
                [k := position => placement.place position]
                afterChosen
                (position positionOk placedAt =>
                  match keyed: layout.keyOf light with
                    | Some spot =>
                      Witness placement
                        (Witness spot
                          (Both placed
                            (Both member
                              (Both keyed
                                (rewrite Result.okInjective positionOk then Result.okInjective placedAt))))))))
