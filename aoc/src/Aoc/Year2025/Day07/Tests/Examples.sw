--| Day 7's tests: the example from the puzzle and unit tests.
--
-- Kept apart from the program, so `stitchwort run Aoc.Year2025.Day07.main`
-- doesn't check them.

namespace Aoc.Year2025.Day07.Tests
import Aoc.Year2025.Day07 (..)
import Std (Bool, Fail, IO, List, Option, Pair, Result, Text, Vec)

def example: List Text := """
  .......S.......
  ...............
  .......^.......
  ...............
  ......^.^......
  ...............
  .....^.^.^.....
  ...............
  ....^.^...^....
  ...............
  ...^.^...^.^...
  ...............
  ..^...^.....^..
  ...............
  .^.^.^.^.^...^.
  ...............
  """.lines

def row4 (a b c d: x): Vec x 4 := [a, b, c, d]

test "find start" :=
  (findStart example, findStart ["..", ".S", "S."], findStart [".."]) == (Some (0, 7), Some (1, 1), None)
test "manifold" :=
  let manifold := parseManifold example
  (manifold.width, manifold.start.toNat, manifold.rows.length) == (15, 7, 15)
test "splitter row" :=
  ((splitterRow 5 ".^.").toList, (splitterRow 2 ".^.").toList) == ([False, True, False, False, False], [False, True])
test "fall" := (fall (row4 False True False False) (row4 True True False False)).toList == [True, False, True, False]
test "split row" := (splitRow (row4 False True False True) (row4 2 3 4 5)).toList == [2, 6, 4, 5]
test "example part 1" := solvePart1 (parseManifold example) == 21
test "example part 2" := solvePart2 (parseManifold example) == 40
test "splitter at the left edge" :=
  let manifold := parseManifold ["S.", "^.", ".."]
  (solvePart1 manifold, solvePart2 manifold) == (1, 2)
test "splitter at the right edge" :=
  let manifold := parseManifold [".S", ".^", ".^"]
  (solvePart1 manifold, solvePart2 manifold) == (1, 2)
test "beams merge" :=
  let manifold := parseManifold ["..S..", "..^..", ".^.^.", "..^.."]
  (solvePart1 manifold, solvePart2 manifold) == (4, 6)
test "nothing below S" :=
  let manifold := parseManifold ["^^", ".S"]
  (solvePart1 manifold, solvePart2 manifold) == (0, 1)
test "no S" := (parseManifoldOption ["..^.."]).map solvePart1 == None

--| What `main` prints and how it ends, for some input lines.
def ran (lines: List Text): Pair (List Text) (Result Bool Text) :=
  IO.simulate lines (() => Result.map (Fail.toResult main) (u => True))

test "main with no S" := ran ["..^.."] == MkPair [] (Err "expected a line with an S, got none")
test "main with a final blank line" := ran ["..S..", "..^..", ""] == MkPair ["Part 1: 1", "Part 2: 2"] (Ok True)

--| The strict parser: what it rejects, and what it still accepts.
test "an unknown character" :=
  ran ["..S..", "..x.."] == MkPair [] (Err "line 2, column 3: expected '.', '^', 'S' or the end of the line, got 'x'")
test "the first unknown character wins" :=
  ran ["..S?", "a"] == MkPair [] (Err "line 1, column 4: expected '.', '^', 'S' or the end of the line, got '?'")
test "a space is not empty space" :=
  ran ["S.", ". "] == MkPair [] (Err "line 2, column 2: expected '.', '^', 'S' or the end of the line, got ' '")
test "a lower-case s" :=
  ran ["..s.."] == MkPair [] (Err "line 1, column 3: expected '.', '^', 'S' or the end of the line, got 's'")
test "an unknown character beats a missing S" :=
  ran ["..x.."] == MkPair [] (Err "line 1, column 3: expected '.', '^', 'S' or the end of the line, got 'x'")
test "check with no S" := Result.map (checkManifold ["...."]) (.width) == Err "expected a line with an S, got none"
test "the manifold is what the parser reads" :=
  let manifold := (checkManifold example).orFail
  (manifold.width, manifold.start.toNat, manifold.rows.length) == (15, 7, 15)
test "one column, both branches leave" := ran ["S", "^", "."] == MkPair ["Part 1: 1", "Part 2: 2"] (Ok True)
test "a short intermediate row is padded" :=
  ran ["..S..", "..^..", ".", ".^.^."] == MkPair ["Part 1: 3", "Part 2: 4"] (Ok True)
test "S below another S" := ran ["S", ".S", "^"] == MkPair ["Part 1: 1", "Part 2: 2"] (Ok True)
