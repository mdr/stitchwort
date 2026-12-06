--| Part 2's run in two halves: laying out and checking the grid, as part 1 does, then the search for
--| the one orientation that fits the anchors.

namespace Aoc.Year2026.Day06.Proofs
import Aoc.Year2026.Day06 (..)
import Aoc.Year2026.Day06.Spec (..)
import Aoc.Common (Coords, Position, YDown)
import Std (Exists, Fail, List, Option, Result)

--| `solvePart2` after the grid is laid out and checked.
def solveLaidOut (layout: Layout) (anchors: List Anchor) (light: LightId): {Fail} Coords YDown :=
  let anchored := anchors.map (anchor => (layout.positionOf anchor.light, anchor.at))
  let placement :=
    orientations.filterMap (fitPlacement anchored)
      |> .only
      |> .orFail "no single orientation puts the anchors where they go"
  placement.place (layout.positionOf light)

--| `solvePart2` from the wiring on.
def solveWiring2 (wiring: Wiring) (anchors: List Anchor) (light: LightId): {Fail} Coords YDown :=
  let side := sideFor (gridReach wiring)
  let layout := placeLights (layOut wiring side)
  layout.checkFits wiring side
  solveLaidOut layout anchors light

theorem solvePart2Wiring ∀ (manual: Manual) (anchors: List Anchor) (light: LightId):
    Fail.toResult (() => solvePart2 manual anchors light)
      = Fail.toResult (() => solveWiring2 manual.toWiring anchors light) :=
  byComputing

theorem sideOk ∀ (wiring: Wiring) (reach: Nat)
    (reachOk: Fail.toResult (() => gridReach wiring) = Ok reach):
    Fail.toResult (() => sideFor (gridReach wiring)) = Ok (sideFor reach) :=
  rewrite Fail.toResultThen (() => gridReach wiring) (found => sideFor found), reachOk

theorem solveWiring2Steps ∀ (wiring: Wiring) (anchors: List Anchor) (light: LightId) (side: Nat)
    (grid: Grid side) (layout: Layout)
    (sideGiven: Fail.toResult (() => sideFor (gridReach wiring)) = Ok side)
    (gridOk: Fail.toResult (() => layOut wiring side) = Ok grid)
    (placeOk: Fail.toResult (() => placeLights grid) = Ok layout)
    (passes: layout.fitsWiring wiring side = True):
    Fail.toResult (() => solveWiring2 wiring anchors light) = Fail.toResult (() => solveLaidOut layout anchors light) :=
  rewrite Fail.toResultThen (() => sideFor (gridReach wiring)) (side =>
        let made := placeLights (layOut wiring side)
        made.checkFits wiring side
        solveLaidOut made anchors light),
      sideGiven,
      Fail.toResultThen (() => placeLights (layOut wiring side)) (placed =>
        placed.checkFits wiring side
        solveLaidOut placed anchors light),
      Fail.toResultThen (() => layOut wiring side) (laid => placeLights laid),
      gridOk,
      placeOk,
      Fail.toResultThen (() => layout.checkFits wiring side) (_ => solveLaidOut layout anchors light),
      passes

theorem solveWiring2Sound ∀ (wiring: Wiring) (anchors: List Anchor) (light: LightId) (coords: Coords YDown)
    (solved: Fail.toResult (() => solveWiring2 wiring anchors light) = Ok coords):
    ∃ (reach side: Nat) (grid: Grid side) (layout: Layout) => Fail.toResult (() => gridReach wiring) = Ok reach
      ∧ sideFor reach = side
      ∧ Fail.toResult (() => placeLights grid) = Ok layout
      ∧ layout.fitsWiring wiring side = True
      ∧ Fail.toResult (() => solveLaidOut layout anchors light) = Ok coords :=
  Fail.thenEqOk
    [t := () => sideFor (gridReach wiring)]
    [k := side =>
      let layout := placeLights (layOut wiring side)
      layout.checkFits wiring side
      solveLaidOut layout anchors light]
    solved
    (side sideGiven afterSide =>
      Fail.thenEqOk [t := () => gridReach wiring] [k := found => sideFor found] sideGiven (reach reachOk sideMade =>
        Fail.thenEqOk
          [t := () => placeLights (layOut wiring side)]
          [k := placed =>
            placed.checkFits wiring side
            solveLaidOut placed anchors light]
          afterSide
          (layout layoutOk afterLayout =>
            Fail.thenEqOk
              [t := () => layOut wiring side]
              [k := laid => placeLights laid]
              layoutOk
              (grid gridOk placeOk =>
                Fail.thenEqOk
                  [t := () => layout.checkFits wiring side]
                  [k := _ => solveLaidOut layout anchors light]
                  afterLayout
                  (_ checked rest =>
                    match passes: layout.fitsWiring wiring side with
                      | True =>
                        Witness reach
                          (Witness side
                            (Witness grid
                              (Witness layout
                                (Both reachOk
                                  (Both (Result.okInjective sideMade) (Both placeOk (Both passes rest))))))))))))

theorem solveLaidOutOk ∀ (layout: Layout) (anchors: List Anchor) (light: LightId)
    (placement: Placement) (position: Position)
    (placed: ∀ (anchor ∈ anchors) => ∃ (position: Position) => layout.keyOf anchor.light = Some position)
    (chosen: orientations.filterMap (fitPlacement (anchoredOn layout anchors)) = [placement])
    (lightAt: layout.keyOf light = Some position):
    Fail.toResult (() => solveLaidOut layout anchors light) = Ok (placement.place position) :=
  let message := "no single orientation puts the anchors where they go"
  rewrite Fail.toResultThen (() => anchors.map (anchor => (layout.positionOf anchor.light, anchor.at))) (anchored =>
        let picked := orientations.filterMap (fitPlacement anchored) |> .only |> .orFail message
        picked.place (layout.positionOf light)),
      anchoredOk layout anchors placed,
      Fail.toResultThen
        (() => orientations.filterMap (fitPlacement (anchoredOn layout anchors)) |> .only |> .orFail message)
        (.place (layout.positionOf light)),
      Fail.toResultNeed message (orientations.filterMap (fitPlacement (anchoredOn layout anchors))).only,
      chosen,
      Fail.toResultThen (() => layout.positionOf light) (found => placement.place found),
      positionOfOk layout light position lightAt

theorem solveLaidOutSound ∀ (layout: Layout) (anchors: List Anchor) (light: LightId) (coords: Coords YDown)
    (solved: Fail.toResult (() => solveLaidOut layout anchors light) = Ok coords):
    ∃ (placement: Placement) (position: Position) => (∀ (anchor ∈ anchors) => ∃ (position: Position) => layout.keyOf
        anchor.light
      = Some position)
      ∧ placement ∈ orientations.filterMap (fitPlacement (anchoredOn layout anchors))
      ∧ layout.keyOf light = Some position
      ∧ placement.place position = coords :=
  let message := "no single orientation puts the anchors where they go"
  Fail.thenEqOk
    [t := () => anchors.map (anchor => (layout.positionOf anchor.light, anchor.at))]
    [k := anchored =>
      let placement := orientations.filterMap (fitPlacement anchored) |> .only |> .orFail message
      placement.place (layout.positionOf light)]
    solved
    (anchored anchoredRead afterAnchored =>
      let (anchoredSame, placed) := anchoredSound layout anchors anchored anchoredRead
      Fail.thenEqOk
        [t := () => orientations.filterMap (fitPlacement anchored) |> .only |> .orFail message]
        [k := (.place (layout.positionOf light))]
        afterAnchored
        (placement chosenOk afterChosen =>
          match only: (orientations.filterMap (fitPlacement anchored)).only with
            | Some found =>
              let foundSame: found = placement := Result.okInjective chosenOk
              let member: placement ∈ orientations.filterMap (fitPlacement (anchoredOn layout anchors)) :=
                rewrite <- anchoredSame, (List.onlySome _ found).forward only, foundSame then Inl byComputing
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
