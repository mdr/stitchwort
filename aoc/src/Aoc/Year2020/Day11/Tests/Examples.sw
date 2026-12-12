--| Day 11's puzzle examples: the layout, its first rounds and both answers,
--| part 2's three examples of what a passenger sees, and the program's
--| rounds against the spec's on the example.

namespace Aoc.Year2020.Day11.Tests
import Aoc.Year2020.Day11 (..)
import Aoc.Year2020.Day11 (Spec)
import Aoc.Common (Position)
import Std (Fail, Nat, Option, Result, Text)

def parsed (input: Text): Result Layout Text := Fail.toResult (() => parseLayout input)

--| How many occupied seats the passenger at `at` has in view by `rule`.
def occupiedInView (layout: Layout) (rule: Rule) (at: Position): Nat :=
  let find := layout.grid.lookup
  (rule.inView find at).count (near => find near == Some Occupied)

def example: Text := """
  L.LL.LL.LL
  LLLLLLL.LL
  L.L.L..L..
  LLLL.LL.LL
  L.LL.LL.LL
  L.LLLLL.LL
  ..L.L.....
  LLLLLLLLLL
  L.LLLLLL.L
  L.LLLLL.LL
  """

--| The example after one round, by either rule: every seat fills.
def afterOne: Text := """
  #.##.##.##
  #######.##
  #.#.#..#..
  ####.##.##
  #.##.##.##
  #.#####.##
  ..#.#.....
  ##########
  #.######.#
  #.#####.##
  """

--| After two rounds of part 1's rules.
def afterTwoAdjacent: Text := """
  #.LL.L#.##
  #LLLLLL.L#
  L.L.L..L..
  #LLL.LL.L#
  #.LL.LL.LL
  #.LLLL#.##
  ..L.L.....
  #LLLLLLLL#
  #.LLLLLL.L
  #.#LLLL.##
  """

--| After two rounds of part 2's rules.
def afterTwoSight: Text := """
  #.LL.LL.L#
  #LLLLLL.LL
  L.L.L..L..
  LLLL.LL.LL
  L.LL.LL.LL
  L.LLLLL.LL
  ..L.L.....
  LLLLLLLLL#
  #.LLLLLL.L
  #.LLLLL.L#
  """

--| The empty seat at row 4, column 3 sees eight occupied seats.
def seesEight: Text := """
  .......#.
  ...#.....
  .#.......
  .........
  ..#L....#
  ....#....
  .........
  #........
  ...#.....
  """

--| The left empty seat sees only the other empty one, which hides the
--| occupied seats behind it.
def seesOne: Text := """
  .............
  .L.L.#.#.#.#.
  .............
  """

--| The empty seat in the middle sees no occupied seats.
def seesNone: Text := """
  .##.##.
  #.#.#.#
  ##...##
  ...L...
  ##...##
  #.#.#.#
  .##.##.
  """

test "example, 10 rows of 10" :=
  let layout := parseLayout example
  (layout.grid.height, layout.grid.width) == (10, 10)
test "a bad character fails" := not (parsed "L.X\n").isOk
test "a ragged row fails" := not (parsed "L.L\nLL\n").isOk

test "example, part 1's first round" :=
  let layout := parseLayout example
  Nat.iterate 1 (.round (adjacentRule.planFor layout)) layout == parseLayout afterOne
test "example, part 1's second round" :=
  let layout := parseLayout example
  Nat.iterate 2 (.round (adjacentRule.planFor layout)) layout == parseLayout afterTwoAdjacent
test "example, part 2's first round" :=
  let layout := parseLayout example
  Nat.iterate 1 (.round (layout.sightRule.planFor layout)) layout == parseLayout afterOne
test "example, part 2's second round" :=
  let layout := parseLayout example
  Nat.iterate 2 (.round (layout.sightRule.planFor layout)) layout == parseLayout afterTwoSight

test "example, part 1" := (parseLayout example).settledOccupied adjacentRule == Some 37
test "example, part 2" :=
  let layout := parseLayout example
  layout.settledOccupied layout.sightRule == Some 26

test "part 2, eight occupied in sight" :=
  let layout := parseLayout seesEight
  occupiedInView layout layout.sightRule { row = 4, column = 3 } == 8
test "part 2, the near empty seat hides the rest" :=
  let layout := parseLayout seesOne
  (
    layout.sightRule.inView layout.grid.lookup { row = 1, column = 1 },
    occupiedInView layout layout.sightRule { row = 1, column = 1 }
  )
    == ([{ row = 1, column = 3 }], 0)
test "part 2, nothing occupied in sight" :=
  let layout := parseLayout seesNone
  occupiedInView layout layout.sightRule { row = 3, column = 3 } == 0
test "part 1, the same seats see two" :=
  let layout := parseLayout seesEight
  occupiedInView layout adjacentRule { row = 4, column = 3 } == 2

test "a seat alone fills and stays" :=
  let layout := parseLayout "L\n"
  layout.settledOccupied adjacentRule == Some 1 ∧ layout.settledOccupied layout.sightRule == Some 1
test "floor only, nothing to fill" := (parseLayout "...\n").settledOccupied adjacentRule == Some 0

-- The program's rounds are the spec's, run side by side on the example.
test "spec, part 1's rounds" :=
  let layout := parseLayout example
  [0, 1, 2, 3, 4, 5].all (count =>
    (Nat.iterate count (.round (adjacentRule.planFor layout)) layout) == Nat.iterate count Spec.adjacentRound layout)
test "spec, part 2's rounds" :=
  let layout := parseLayout example
  [0, 1, 2, 3, 4, 5, 6].all (count =>
    (Nat.iterate count (.round (layout.sightRule.planFor layout)) layout) == Nat.iterate count Spec.sightRound layout)
test "spec, the example settles after 5 and 6 rounds" :=
  let layout := parseLayout example
  let one := Nat.iterate 5 Spec.adjacentRound layout
  let two := Nat.iterate 6 Spec.sightRound layout
  (Spec.adjacentRound one == one, Spec.occupiedSeats one, Spec.sightRound two == two, Spec.occupiedSeats two)
    == (True, 37, True, 26)
test "spec, eight directions" := Spec.directions == compass
