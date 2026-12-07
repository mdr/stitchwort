namespace Aoc.Common.Tests
import Aoc.Common (
  Completeness,
  Constraint,
  Inference,
  Position,
  Problem,
  Propagator,
  Pruning,
  Uniqueness,
  Values,
  Wake
)
import Std (Int, List, Map, Nat, Option, Set, Text)

def gap (a b: Nat): Nat := if a > b then a - b else b - a

--| Three variables in a row on the numbers 0 to 2, each a step from the next, no value twice,
--| the first at 0.
def path: Problem Nat Nat :=
  let values := (_: Nat) => Among [0, 1, 2].toSet
  let step := (a b: Nat) => gap a b == 1
  {
    variables = [0, 1, 2],
    values,
    constraints = [
      Constraint.link 0 1 step [Propagator.forward],
      Constraint.link 1 2 step [Propagator.forward],
      Constraint.allDifferent [0, 1, 2],
      Constraint.is 0 0
    ]
  }

test "a path of three from 0 is 0, 1, 2" := path.solutions.finished == Some [[(0, 0), (1, 1), (2, 2)].toMap]

--| Two rows `apart` rows apart aren't `apart` columns apart.
def diagonals (size: Nat): List (Constraint Nat Nat) :=
  [ for first in 0 ..< size,
        second in 0 ..< size,
        if first < second =>
    Constraint.link first second (one other => gap one other != second - first) [Propagator.forward] ]

--| One queen a row on a `size` by `size` board, each variable a row's column, no two sharing a
--| column.
def queens (size: Nat): Problem Nat Nat :=
  let columns := (0 ..< size).toSet
  let values := (_: Nat) => Among columns
  { variables = 0 ..< size, values, constraints = [Constraint.allDifferent (0 ..< size), ..diagonals size] }

test "four queens have two placements" := (queens 4).solutions.finished.map (.length) == Some 2
test "eight queens have 92 placements" := (queens 8).solutions.finished.map (.length) == Some 92
test "eight queens' first placement" :=
  ((queens 8).solutionsUpTo 1).finished |> .map (.map (.values)) == Some [[0, 4, 7, 5, 2, 6, 1, 3]]

def digits: Set Nat := (1 ..< 10).toSet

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
  {
    variables = cells,
    values = _ => Among digits,
    constraints = [..units.concat.map Constraint.allDifferent, ..givens]
  }

--| The puzzle on Wikipedia's Sudoku page.
def puzzle: List Text :=
  ["53..7....", "6..195...", ".98....6.", "8...6...3", "4..8.3..1", "7...2...6", ".6....28.", "...419..5", "....8..79"]

def answer: List Text :=
  ["534678912", "672195348", "198342567", "859761423", "426853791", "713924856", "961537284", "287419635", "345286179"]

def gridRows (solution: Map Position Nat): List Text :=
  [ for row in 0 ..< 9 =>
    [for column in 0 ..< 9 => (solution.get { row, column }).getOrElse 0].map (.toText) |> Text.concat ]

test "the Sudoku has one solution, the published one" := match (sudoku puzzle).only with
  | Complete (OneSolution solution) => gridRows solution == answer
  | _ => False
test "an empty board has several solutions" := (queens 8).only |> matches | Complete (SeveralSolutions _ _)
test "two queens have no solution" := (queens 2).only |> matches | Complete NoSolution

def bits: Set Nat := [0, 1].toSet

test "ten free bits have 1,024 solutions" :=
  ({ variables = 0 ..< 10, values = _ => Among bits, constraints = [] }: Problem Nat Nat).solutions.finished.map
    (.length)
    == Some 1024

def below: Problem Nat Nat := {
  variables = [0, 1],
  values = _ => Among [0, 1, 2].toSet,
  constraints = [Constraint.link 0 1 (one other => one < other) [Propagator.forward]]
}

test "a link needn't be symmetric" := below.solutions.finished.map (.map (.values)) == Some [[0, 1], [0, 2], [1, 2]]
test "a constraint on an unknown variable never holds" :=
  ({ below | constraints = [Constraint.is 2 0] }).solutions.finished == Some []
test "a variable can't be fixed outside its values" :=
  ({ below | constraints = [Constraint.is 0 3] }).solutions.finished == Some []
test "up to none is none" := (below.solutionsUpTo 0).finished == Some []
test "up to n is the first n" := ((queens 8).solutionsUpTo 5).finished == (queens 8).solutions.finished.map (.take 5)

def queensFully (size: Nat): Problem Nat Nat := { queens size |
  constraints = [
    Constraint.allDifferent (0 ..< size),
    ..[ for first in 0 ..< size,
            second in 0 ..< size,
            if first < second =>
        Constraint.link first second (one other => gap one other != second - first) [Propagator.full] ]
  ]
}

test "full links find the same placements" := (queensFully 8).solutions.finished == (queens 8).solutions.finished

def steps (number: Nat): Set Nat := [number + 1, number - 1].filter (other => other != number && other < 3) |> .toSet

def near (neighboursOf: Nat → Set Nat) (one other: Nat): Bool := other ∈ neighboursOf one && one ∈ neighboursOf other

test "neighbours links find the path" :=
  ({ path |
    constraints = [
      Constraint.link 0 1 (near steps) [Propagator.byNeighbours steps],
      Constraint.link 1 2 (near steps) [Propagator.byNeighbours steps],
      Constraint.allDifferent [0, 1, 2],
      Constraint.is 0 0
    ]
  }).solutions.finished
    == path.solutions.finished

test "neighbours must be neighbours both ways" :=
  ({ below |
    constraints = [
      let lonely := (number: Nat) => if number == 0 then [1].toSet else Set.empty
      Constraint.link 0 1 (near lonely) [Propagator.byNeighbours lonely]
    ]
  }).solutions.finished
    == Some []

--| Queens with the columns told apart pairwise, and the `allDifferent` only checked.
def queensPairwise (size: Nat): Problem Nat Nat :=
  let rows := (0 ..< size)
  let apart := rows.pairs.map (match | (first, second) => Constraint.different first second)
  { queens size | constraints = [..diagonals size, ..apart, (Constraint.allDifferent rows).checkOnly] }

test "pairwise different finds the same placements" :=
  (queensPairwise 8).solutions.finished == (queens 8).solutions.finished

--| Three variables on 0 to 2 with nothing pruning: the check alone rules out repeats.
def unpruned: Problem Nat Nat := {
  variables = [0, 1, 2],
  values = (_: Nat) => Among [0, 1, 2].toSet,
  constraints = [(Constraint.allDifferent [0, 1, 2]).checkOnly]
}

test "a check-only constraint still holds of every solution" := unpruned.solutions.finished.map (.length) == Some 6
test "different settles nothing by itself" :=
  ({ unpruned | constraints = [Constraint.different 0 1] }).solutions.finished.map (.length) == Some 18

--| `second` is `first` plus `offset`, solved either way.
def offset (first second: Nat) (by: Int): Constraint Nat Int := Constraint.equation [
  {
    target = second,
    sources = [first],
    value = match
      | [one] => Some (one + by)
      | _ => None
  },
  {
    target = first,
    sources = [second],
    value = match
      | [other] => Some (other - by)
      | _ => None
  }
]

--| Integers with no bounds, the first three below the second.
def unbounded (constraints: List (Constraint Nat Int)): Problem Nat Int := {
  variables = [0, 1],
  values = _ => Unrestricted,
  constraints = [offset (first := 0) (second := 1) (by := 3), ..constraints]
}

test "an equation is solved backwards" :=
  (unbounded [Constraint.is 1 10]).deduce |> matches | Deduced known => known == [(0, 7), (1, 10)].toMap
test "a conflict names the variable and the constraint" :=
  (unbounded [Constraint.is 1 10, Constraint.is 0 0]).deduce |> matches | Conflict 1 0
test "deducing settles only what follows" := (unbounded []).deduce |> matches | Deduced known => known.isEmpty
test "search says when it had nothing to try" :=
  (unbounded []).solutions |> matches | Unbounded variables found => variables == [0, 1].toSet && found.isEmpty
test "an equation gives an unbounded variable its candidates" :=
  ({ unbounded [] |
    values = (variable: Nat) => if variable == 0 then Among [1, 2].toSet else Unrestricted
  }).solutions.finished
    == Some [[(0, 1), (1, 4)].toMap, [(0, 2), (1, 5)].toMap]
--| The second is 7 once the first, from 1 to 3, is at least 2; otherwise nothing bounds it.
def partlyBounded: Problem Nat Int :=
  let fixed: Constraint Nat Int := {
    scope = [0, 1],
    holds = _ => True,
    propagators = [
      { wake = WhenSettled, narrow = store _ => if (store.value 0).getOrElse 0 >= 2 then [Keep 1 [7].toSet] else [] }
    ]
  }
  {
    variables = [0, 1],
    values = (variable: Nat) => if variable == 0 then Among [1, 2, 3].toSet else Unrestricted,
    constraints = [fixed]
  }

test "search goes on past what it can't try" :=
  partlyBounded.solutions
    |> matches
      | Unbounded variables found => variables == [1].toSet && found == [[(0, 2), (1, 7)].toMap, [(0, 3), (1, 7)].toMap]
test "two found are several, though search didn't finish" :=
  partlyBounded.only |> matches | Complete (SeveralSolutions _ _)
