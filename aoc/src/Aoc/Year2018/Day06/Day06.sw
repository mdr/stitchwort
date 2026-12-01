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
  IO.print "Part 2: ${solvePart2 coordinates (limit := 10000)}"

--| A point of the grid, `0, 0` at the top left. The puzzle's coordinates
--| are locations too.
type Location = Coords YDown

--| What a location is closest to: one coordinate, or a tie between two or
--| more, which counts towards no one's area.
type NearestCoordinate = | Closest (coordinate: Location) | Tied

--| The puzzle input: one coordinate per line, and at least one.
def parseCoordinates (input: Text): {Fail} NonEmptyList Location :=
  Parse.eachLine input location |> .nonEmpty |> .orFail "there are no coordinates"

def location(): {Parse Char} Location := { x = Parse.int(), y = (Parse.text ", "; Parse.int()) }

--| The coordinate closest to `location`, if only one is.
def findNearestCoordinate (coordinates: List Location) (location: Location): NearestCoordinate :=
  match coordinates.minAllBy (.distance location) with
    | [only] => Closest only
    | _ => Tied

--| The smallest box holding every coordinate.
def boundingBox (coordinates: NonEmptyList Location): Box YDown := {
  low = { x = coordinates.minimumOf .x, y = coordinates.minimumOf .y },
  high = { x = coordinates.maximumOf .x, y = coordinates.maximumOf .y }
}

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
  let owners := box.locations |> .map (location => (location, findNearestCoordinate coordinates.toList location))
  let infinite := owners.filterMap (match some | (location, Closest owner) if onEdge box location => owner) |> .toSet
  owners.filterMap (match some | (_, Closest owner) if owner ∉ infinite => owner) |> Map.counts |> .values |> .maximum

--| The sum of the distances from `location` to every coordinate.
def totalDistance (coordinates: NonEmptyList Location) (location: Location): Nat :=
  coordinates.toList.map (.distance location) |> .sum

--| How many locations have a total distance under `limit`. Only the box's
--| locations are counted: a location outside the box is some steps out
--| from the nearest location on its edge, and each step adds 1 to the
--| distance to every coordinate, so its total is that edge location's plus
--| the number of coordinates for each step. So if every edge total plus
--| one step's worth is at least `limit`, nothing outside counts; otherwise
--| it fails rather than miss part of the region.
def solvePart2 (coordinates: NonEmptyList Location) (limit: Nat): {Fail} Nat :=
  let box := boundingBox coordinates
  let edge := box.locations.filter (onEdge box)
  if edge.any (location => totalDistance coordinates location + coordinates.length < limit) then
    Fail.fail "the region may reach beyond the coordinates' bounding box"
  else box.locations.count (location => totalDistance coordinates location < limit)
