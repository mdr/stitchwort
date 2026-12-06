namespace Aoc.Common.Tests
import Aoc.Common (Constraint, Position, Problem)
import Std (List, Map, Nat, Option, Set, Text)

def gap (a b: Nat): Nat := if a > b then a - b else b - a

--| Three variables in a row on the numbers 0 to 2, each a step from the next, no value twice,
--| the first at 0.
def path: Problem Nat Nat :=
  let values := (_: Nat) => [0, 1, 2].toSet
  let step := (a b: Nat) => gap a b == 1
  {
    variables = [0, 1, 2],
    values,
    constraints = [
      Constraint.link 0 1 step,
      Constraint.link 1 2 step,
      Constraint.allDifferent [0, 1, 2],
      Constraint.is 0 0
    ]
  }

test "a path of three from 0 is 0, 1, 2" := path.solutions == [[(0, 0), (1, 1), (2, 2)].toMap]

--| One queen a row on a `size` by `size` board, each variable a row's column. No two share a
--| column, and two rows `apart` rows apart aren't `apart` columns apart.
def queens (size: Nat): Problem Nat Nat :=
  let columns := (List.range 0 size).toSet
  let values := (_: Nat) => columns
  let diagonals :=
    [ for first in 0 ..< size,
          second in 0 ..< size,
          if first < second =>
      Constraint.link first second (one other => gap one other != second - first) ]
  { variables = List.range 0 size, values, constraints = [Constraint.allDifferent (List.range 0 size), ..diagonals] }

test "four queens have two placements" := (queens 4).solutions.length == 2
test "eight queens have 92 placements" := (queens 8).solutions.length == 92
test "eight queens' first placement" := (queens 8).solutionsUpTo 1 |> .map (.values) == [[0, 4, 7, 5, 2, 6, 1, 3]]

def digits: Set Nat := (List.range 1 10).toSet

--| A grid's cells, each row given as nine characters, `.` for blank.
def sudoku (rows: List Text): Problem Position Nat :=
  let cells := [for row in 0 ..< 9, column in 0 ..< 9 => { row, column }]
  def box (cell: Position): Nat := cell.row / 3 * 3 + cell.column / 3
  let units :=
    [ for index in 0 ..< 9 =>
      [cells.filter (.row == index), cells.filter (.column == index), cells.filter (cell => box cell == index)] ]
  let givens :=
    [ for (row, line) in rows.withIndex,
          (column, char) in line.chars.withIndex,
          if char != '.' =>
      Constraint.is { row, column } (char.toNat - '0'.toNat) ]
  { variables = cells, values = _ => digits, constraints = [..units.concat.map Constraint.allDifferent, ..givens] }

--| The puzzle on Wikipedia's Sudoku page.
def puzzle: List Text :=
  ["53..7....", "6..195...", ".98....6.", "8...6...3", "4..8.3..1", "7...2...6", ".6....28.", "...419..5", "....8..79"]

def answer: List Text :=
  ["534678912", "672195348", "198342567", "859761423", "426853791", "713924856", "961537284", "287419635", "345286179"]

def gridRows (solution: Map Position Nat): List Text :=
  [ for row in 0 ..< 9 =>
    [for column in 0 ..< 9 => (solution.get { row, column }).getOrElse 0].map (.toText) |> Text.concat ]

test "the Sudoku has one solution, the published one" := (sudoku puzzle).only.map gridRows == Some answer

def bits: Set Nat := [0, 1].toSet

test "ten free bits have 1,024 solutions" :=
  ({ variables = List.range 0 10, values = _ => bits, constraints = [] }: Problem Nat Nat).solutions.length == 1024

def below: Problem Nat Nat :=
  { variables = [0, 1], values = _ => [0, 1, 2].toSet, constraints = [Constraint.link 0 1 (one other => one < other)] }

test "a link needn't be symmetric" := below.solutions.map (.values) == [[0, 1], [0, 2], [1, 2]]
test "a constraint on an unknown variable never holds" :=
  ({ below | constraints = [Constraint.is 2 0] }).solutions == []
test "a variable can't be fixed outside its values" := ({ below | constraints = [Constraint.is 0 3] }).solutions == []
test "up to none is none" := below.solutionsUpTo 0 == []
test "up to n is the first n" := (queens 8).solutionsUpTo 5 == (queens 8).solutions.take 5

def queensFully (size: Nat): Problem Nat Nat := { queens size |
  constraints = [
    Constraint.allDifferent (List.range 0 size),
    ..[ for first in 0 ..< size,
            second in 0 ..< size,
            if first < second =>
        Constraint.linkFully first second (one other => gap one other != second - first) ]
  ]
}

test "full links find the same placements" := (queensFully 8).solutions == (queens 8).solutions

def steps (number: Nat): Set Nat := [number + 1, number - 1].filter (other => other != number && other < 3) |> .toSet

test "neighbours links find the path" :=
  ({ path |
    constraints = [
      Constraint.neighbours 0 1 steps,
      Constraint.neighbours 1 2 steps,
      Constraint.allDifferent [0, 1, 2],
      Constraint.is 0 0
    ]
  }).solutions
    == path.solutions

test "neighbours must be neighbours both ways" :=
  ({ below |
    constraints = [Constraint.neighbours 0 1 (number => if number == 0 then [1].toSet else Set.empty)]
  }).solutions
    == []
