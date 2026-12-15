--| The facts a `Region` carries, proved from how `parseRegion` reads it:
--| its robots are on Robot tiles, each on its own, and none can reach another.

namespace Aoc.Year2026.Day10
import Std (Bool, DecEq, Eq, Exists, Graph, List, NonEmptyList, Option)
import Aoc.Common (Grid, Position)
import Aoc.Common.Proofs (cellPositionsDistinct, keptCell, memGridPositionsWhere)

theorem robotsApart ∀ (graph: Graph Position) (robots: RobotPositions) (reachesAnother: Position → Bool)
    (means: ∀ (robot: Position) => reachesAnother robot
      = robots.any (other => other != robot && other ∈ graph.reachable [robot]))
    [auto found: robots.find reachesAnother = None]:
    ∀ (robot other ∈ robots) => robot ≠ other → ¬graph.Reachable [robot] other :=
  robot atRobot other atOther different reaches =>
    let reached := graph.reachable [robot]
    let alone: robots.any (other => other != robot && other ∈ reached) = False :=
      rewrite <- means robot then NonEmptyList.findNoneFails robots reachesAnother found robot atRobot
    let notOther :=
      (NonEmptyList.anyReadsFalse robots (other => other != robot && other ∈ reached)).forward alone other atOther
    match (Bool.andReadsFalse (other != robot) (other ∈ reached)).forward notOther with
      | Inl same => different (DecEq.neFalse other robot same).flipped
      | Inr missing =>
        Bool.trueNotFalse (Eq.trans ((Graph.reachableIff graph [robot] other).backward reaches).flipped missing)

--| The robots read from the Robot tiles are on Robot tiles...
theorem robotsOnRobotTiles ∀ (tiles: Grid Tile) (robots: RobotPositions)
    [auto read: (tiles.positionsWhere (== Robot)).nonEmpty = Some robots]:
    ∀ (robot ∈ robots) => tiles.at robot = Some Robot :=
  let listed := List.toListOfNonEmpty (tiles.positionsWhere (== Robot)) robots read
  robot member =>
    let inList: robot ∈ tiles.positionsWhere (== Robot) :=
      rewrite <- listed then (NonEmptyList.memToList robot robots).forward member
    Exists.elim ((memGridPositionsWhere tiles (== Robot) robot).forward inList) (tile both =>
      rewrite both.left, DecEq.sound both.right)

--| ...and no two are on the same tile.
theorem robotsOwnTiles ∀ (tiles: Grid Tile) (robots: RobotPositions)
    [auto read: (tiles.positionsWhere (== Robot)).nonEmpty = Some robots]:
    robots.toList.Distinct :=
  let listed := List.toListOfNonEmpty (tiles.positionsWhere (== Robot)) robots read
  let kept :=
    List.distinctMapFilterMap
      (match some | (here, tile) if tile == Robot => here)
      Pair.fst
      (position => position)
      (cell position made => (keptCell (== Robot) cell.fst cell.snd position made).left.flipped)
      tiles.cells
      (cellPositionsDistinct tiles.rows)
  let positions: (tiles.positionsWhere (== Robot)).Distinct :=
    rewrite <- List.mapId (tiles.positionsWhere (== Robot)) then kept
  rewrite <- listed at positions then positions
