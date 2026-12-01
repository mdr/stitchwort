--| Advent of Code 2018, day 6: Chronal Coordinates. The input is a list of
--| coordinates, one `x, y` pair per line.
--|
--|   $ stitchwort run Aoc.Year2018.Day06.main < inputs/2018/day06.txt
--|
--| The tests are in `Aoc.Year2018.Day06.Tests` (Tests/).

namespace Aoc.Year2018.Day06
import Aoc.Common (Box, Coords, YDown)
import Std (Fail, Int, IO, List, Map, Nat, NonEmptyList, Option, Parse, Set, Text)

def main(): {IO, Fail} () :=
  let coordinates := IO.readAll() |> parseCoordinates
  IO.print "Part 1: ${solvePart1 coordinates |> .orFail "every area is infinite"}"

--| A point of the grid, `0, 0` at the top left. The puzzle's coordinates
--| are locations too.
type Location = Coords YDown

--| What a location is closest to: one coordinate, or a tie between two or
--| more, which counts towards no one's area.
type Nearest = | Closest (coordinate: Location) | Tied

--| The puzzle input: one coordinate per line, and at least one.
def parseCoordinates (input: Text): {Fail} NonEmptyList Location :=
  Parse.eachLine input location |> .nonEmpty |> .orFail "there are no coordinates"

def location(): {Parse Char} Location := { x = Parse.int(), y = (Parse.text ", "; Parse.int()) }

--| The coordinate closest to `location`, if only one is.
def nearest (coordinates: List Location) (location: Location): Nearest :=
  match coordinates.minAllBy (.distance location) with
    | [only] => Closest only
    | _ => Tied

--| The smallest box holding every coordinate.
def boundingBox (coordinates: NonEmptyList Location): Box YDown := {
  low = { x = coordinates.minimumOf .x, y = coordinates.minimumOf .y },
  high = { x = coordinates.maximumOf .x, y = coordinates.maximumOf .y }
}

--| Every location in the box, edges included.
def locationsIn (box: Box YDown): List Location :=
  [ for down in 0 ..= (box.high.y - box.low.y).natAbs,
        across in 0 ..= (box.high.x - box.low.x).natAbs =>
    { x = box.low.x + across.toInt, y = box.low.y + down.toInt } ]

--| Whether the location is on the box's edge.
def onEdge (box: Box YDown) (location: Location): Bool :=
  location.x == box.low.x || location.x == box.high.x || location.y == box.low.y || location.y == box.high.y

--| The size of the largest finite area. A coordinate closest to a location
--| on the box's edge has an infinite area: from there, every step outwards
--| adds 1 to the distance to every coordinate, so it stays closest forever.
--| Every other coordinate's area lies inside the box. `None` if every area
--| is infinite.
def solvePart1 (coordinates: NonEmptyList Location): Option Nat :=
  let box := boundingBox coordinates
  let owners := locationsIn box |> .map (location => (location, nearest coordinates.toList location))
  let infinite := owners.filterMap (match some | (location, Closest owner) if onEdge box location => owner) |> .toSet
  owners.filterMap (match some | (_, Closest owner) if owner ∉ infinite => owner) |> Map.counts |> .values |> .maximum
