--| Day 17's puzzle example: the slice, its cubes in three and four
--| dimensions, the first cycles and both answers, and the program's cycle
--| against the spec's, cube by cube, around the example.

namespace Aoc.Year2020.Day17.Tests
import Aoc.Year2020.Day17 (..)
import Aoc.Year2020.Day17 (Spec)
import Std (Fail, List, Nat, Result, Text)

def parsed (input: Text): Result Slice Text := Fail.toResult (() => parseSlice input)

def example: Text := """
  .#.
  ..#
  ###
  """

test "the example's slice is 3 by 3" :=
  let slice := parseSlice example
  (slice.grid.height, slice.grid.width) == (3, 3)

test "the example's active cubes, in three dimensions" :=
  let slice := parseSlice example
  (slice.pocket (dimensions := 3)).active.toList.map (.coordinates)
    == [[0, 2, 0], [1, 0, 0], [1, 2, 0], [2, 1, 0], [2, 2, 0]]

test "the example's active cubes, in four dimensions" :=
  let slice := parseSlice example
  (slice.pocket (dimensions := 4)).active.toList.map (.coordinates)
    == [[0, 2, 0, 0], [1, 0, 0, 0], [1, 2, 0, 0], [2, 1, 0, 0], [2, 2, 0, 0]]

test "a cube has 26 neighbours in three dimensions" := ({ coordinates = [0, 0, 0] }: Cube).neighbours.length == 26
test "a cube has 80 neighbours in four dimensions" := ({ coordinates = [0, 0, 0, 0] }: Cube).neighbours.length == 80

--| "After 1 cycle", "After 2 cycles", "After 3 cycles": 11, 21 and 38
--| active cubes in the puzzle's pictures.
test "the example's first three cycles, in three dimensions" :=
  let slice := parseSlice example
  (1 ..= 3).map (cycles => Nat.iterate cycles Pocket.cycle (slice.pocket 3) |> .activeCount) == [11, 21, 38]

--| The puzzle's part 2 pictures: 29 cubes after one cycle, 60 after two.
test "the example's first two cycles, in four dimensions" :=
  let slice := parseSlice example
  (1 ..= 2).map (cycles => Nat.iterate cycles Pocket.cycle (slice.pocket 4) |> .activeCount) == [29, 60]

test "the example, part 1" := ((parseSlice example).pocket 3 |> .boot |> .activeCount) == 112
test "the example, part 2" := ((parseSlice example).pocket 4 |> .boot |> .activeCount) == 848

test "a row of another width is an error" := not (parsed ".#.\n..\n###\n").isOk
test "a cube is # or ." := not (parsed ".#.\n.x#\n###\n").isOk

--| Every cube with coordinates from -2 to 4, in three dimensions.
def box: List Cube :=
  let range := (0 ..= 6).map (.toInt - 2)
  [for x in range, y in range, z in range => ({ coordinates = [x, y, z] }: Cube)]

test "the spec's cycle agrees with the program's around the example, twice" :=
  let slice := parseSlice example
  let start := slice.pocket 3
  let once := start.cycle
  box.all (cube => once.active.contains cube == Spec.activeAfter start.active cube)
    && box.all (cube => once.cycle.active.contains cube == Spec.activeAfter once.active cube)
