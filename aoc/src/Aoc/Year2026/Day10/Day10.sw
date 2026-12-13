namespace Aoc.Year2026.Day10
import Std (Fail, Graph, IO, List, Nat, Option, Parse, Text)
import Aoc.Common (Grid, Position, checkGrid)

def main(): {IO, Fail} () :=
  let regions := IO.readAll() |> parseRegions
  IO.print "Part 1: ${solvePart1 regions}"

type Tile = | Crystal | Path | Robot | Shelter

def Tile.isOpen (tile: Tile): Bool := tile != Crystal

type Region = { tiles: Grid Tile }

def parseRegions (input: Text): {Fail} List Region :=
  def parseTile(): {Parse Char} Tile := Parse.pick [("#", Crystal), (".", Path), ("@", Robot), ("S", Shelter)]
  Parse.all input (() => Parse.sections (() => Parse.grid parseTile) |> .toList)
    |> .map (rows => { tiles = rows.toList.map (.toList) |> checkGrid })

def Region.robots (region: Region): List Position := region.tiles.positionsWhere (== Robot)

def Region.shelters (region: Region): List Position := region.tiles.positionsWhere (== Shelter)

def Region.graph (region: Region): Graph Position :=
  region.tiles.graph (position tile => if tile.isOpen then Some 1 else None)

def Position.describe (position: Position): Text := "line ${position.row + 1}, column ${position.column + 1}"

--| The fewest instructions to take the robot at `robot` to the one shelter
--| it can reach; fails unless it can reach exactly one shelter and no other
--| robot, so the robots never meet.
def Region.fewestFor (region: Region) (graph: Graph Position) (robot: Position): {Fail} Nat :=
  let distances := graph.breadthFirst [robot]
  if region.robots.any (other => other != robot && other ∈ distances) then
    Fail.fail "the robot on ${robot.describe} can reach another robot"
  match region.shelters.filterMap distances.get with
    | [steps] => steps
    | [] => Fail.fail "the robot on ${robot.describe} can reach no shelter"
    | _ => Fail.fail "the robot on ${robot.describe} can reach more than one shelter"

def Region.fewestInstructions (region: Region): {Fail} Nat :=
  let graph := region.graph
  region.robots.sumBy (region.fewestFor graph)

def solvePart1 (regions: List Region): {Fail} Nat := regions.map (.fewestInstructions) |> .product
