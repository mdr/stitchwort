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
type NearestCoordinate = | Unique (coordinate: Location) | Tied

--| The puzzle input: one coordinate per line, and at least one.
def parseCoordinates (input: Text): {Fail} NonEmptyList Location :=
  Parse.eachLine input location |> .nonEmpty |> .orFail "there are no coordinates"

def location(): {Parse Char} Location := { x = Parse.int(), y = (Parse.text ", "; Parse.int()) }

--| The coordinate closest to `location`, if only one is.
def findNearestCoordinate (coordinates: List Location) (location: Location): NearestCoordinate :=
  match coordinates.minUniqueBy (.distance location) with
    | Some only => Unique only
    | None => Tied

--| The size of the largest finite area. A coordinate closest to a location
--| on the box's edge has an infinite area: from there, every step outwards
--| adds 1 to the distance to every coordinate, so it stays closest forever.
--| Every other coordinate's area lies inside the box, so it is the number
--| of the box's locations it owns, which is 0 for a coordinate listed twice
--| (the two tie everywhere). `None` if every area is infinite.
def solvePart1 (coordinates: NonEmptyList Location): Option Nat :=
  let box := Box.around coordinates
  let owners := box.locations |> .map (location => (location, findNearestCoordinate coordinates.toList location))
  let infinite := owners.filterMap (match some | (location, Unique owner) if box.onEdge location => owner) |> .toSet
  let counts := owners.filterMap (match some | (_, Unique owner) if owner ∉ infinite => owner) |> Map.counts
  coordinates.toList.filter (coordinate => coordinate ∉ infinite)
    |> .maximumOf (coordinate => counts.getOr coordinate 0)

--| The sum of the distances along `x` from column `x` to every coordinate.
--| A Manhattan distance is the distance along `x` plus the distance along
--| `y`, so a location's total distance is its column's total plus its
--| row's (`rowTotal`).
def columnTotal (coordinates: NonEmptyList Location) (x: Int): Nat :=
  coordinates.sumBy (coordinate => (coordinate.x - x).natAbs)

--| The sum of the distances along `y` from row `y` to every coordinate.
def rowTotal (coordinates: NonEmptyList Location) (y: Int): Nat :=
  coordinates.sumBy (coordinate => (coordinate.y - y).natAbs)

--| How many locations have a total distance under `limit`: the pairs of a
--| column's total and a row's total that add up to less than it.
--|
--| Only columns up to `reach` beyond the coordinates' box can hold the
--| region: past the box, each step out adds 1 to the distance to every
--| coordinate, so a column `reach + 1` steps out has a total of at least
--| the number of coordinates times `reach + 1`, which is more than
--| `limit` with `reach` the limit over the number of coordinates, rounded
--| down. The same holds for rows.
def solvePart2 (coordinates: NonEmptyList Location) (limit: Nat): Nat :=
  let box := Box.around coordinates
  let reach := (limit / coordinates.length).toInt
  let columns := (box.low.x - reach ..= box.high.x + reach).map (columnTotal coordinates)
  let rows := (box.low.y - reach ..= box.high.y + reach).map (rowTotal coordinates)
  rows.sumBy (row => columns.count (column => column + row < limit))
