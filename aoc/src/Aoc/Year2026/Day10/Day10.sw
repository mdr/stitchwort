namespace Aoc.Year2026.Day10
import Std (Fail, Graph, IO, List, Nat, NonEmptyList, Option, Text)
import Aoc.Common (Grid, Position, parseGridWith)

def main(): {IO, Fail} () :=
  let regions := IO.readAll() |> parseRegions
  IO.print "Part 1: ${solvePart1 regions}"

type Tile = | Crystal | Path | Robot | Shelter

def Tile.isOpen (tile: Tile): Bool := tile != Crystal

type Region = { tiles: Grid Tile }

def parseRegions (input: Text): {Fail} NonEmptyList Region :=
  def parseRegion (section: Text): {Fail} Region :=
    { tiles = section |> parseGridWith [('#', Crystal), ('.', Path), ('@', Robot), ('S', Shelter)] }
  input.splitOn "\n\n" |> .map parseRegion

def Region.robots (region: Region): List Position := region.tiles.positionsWhere (== Robot)

def Region.shelters (region: Region): List Position := region.tiles.positionsWhere (== Shelter)

def Region.graph (region: Region): Graph Position :=
  region.tiles.graph (position tile => if tile.isOpen then Some 1 else None)

def Region.fewestInstructions (region: Region): {Fail} Nat :=
  let graph := region.graph
  def shortestPathLengthToShelter (robot: Position): {Fail} Nat :=
    let distances := graph.breadthFirst [robot]
    region.shelters.filterMap distances.get |> .minimum |> .orFail "the robot at ${robot} can reach no shelter"
  region.robots.sumBy shortestPathLengthToShelter

def solvePart1 (regions: NonEmptyList Region): {Fail} Nat := regions.map (.fewestInstructions) |> .product
