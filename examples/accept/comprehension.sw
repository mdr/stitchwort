-- List comprehensions: `[for p in xs, if c => e]` is the nested
-- `flatMap`, `map` and `filterMap` calls a person would write, first
-- generator slowest, results in order (docs/syntax.md, "List
-- comprehensions").
import Std (List, Nat, Pair, Option)

type Position = { row: Nat, column: Nat }

-- The comprehension and the calls by hand are the same term, so each
-- `…ByHand` definition has the same hash as the comprehension beside it.
def gridByHand (height width: Nat): List Position :=
  (0 ..< height).flatMap (row => (0 ..< width).map (column => ({ row, column }: Position)))

def grid (height width: Nat): List Position :=
  [for row in 0 ..< height, column in 0 ..< width => ({ row, column }: Position)]

test "grid" := grid 2 2 == gridByHand 2 2
test "first generator slowest" := [for a in [1, 2], b in [10, 20] => a + b] == [11, 21, 12, 22]

-- A guard keeps a combination only when it holds.
def pairs (numbers: List Nat): List (Pair Nat Nat) :=
  [for (i, x) in numbers.withIndex, (j, y) in numbers.withIndex, if i != j => (x, y)]

def pairsByHand (numbers: List Nat): List (Pair Nat Nat) :=
  numbers.withIndex.flatMap (((i, x)) => numbers.withIndex.filterMap (((j, y)) => if i != j then Some (x, y) else None))

test "pairs" := pairs [1, 2, 3] == [(1, 2), (1, 3), (2, 1), (2, 3), (3, 1), (3, 2)]

-- A later source and the result see earlier names; `let` names a value for
-- what follows.
def triples (n: Nat): List (Pair Nat (Pair Nat Nat)) :=
  [for a in 1 ..= n, b in a ..= n, let c := a + b, if c <= n => (a, b, c)]

test "triples" := triples 4 == [(1, 1, 2), (1, 2, 3), (1, 3, 4), (2, 2, 4)]

-- `some` keeps only the elements its pattern matches.
def present (items: List (Option Nat)): List Nat := [for some (Some x) in items => x]

test "present" := present [Some 1, None, Some 3] == [1, 3]

def roughAt (rows: List (List Bool)): List (List Nat) :=
  [for (row, pixels) in rows.withIndex, some (column, True) in pixels.withIndex => [row, column]]

def roughAtByHand (rows: List (List Bool)): List (List Nat) :=
  rows.withIndex.flatMap (((row, pixels)) => pixels.withIndex.filterMap (match some | (column, True) => [row, column]))

test "rough" := roughAt [[True, False], [False, True]] == [[0, 0], [1, 1]]

-- `some` on an earlier generator, with a guard after it.
def bigPairs (items: List (Option Nat)): List (Pair Nat Nat) :=
  [for some (Some x) in items, if x > 1, y in 0 ..< x => (x, y)]

test "bigPairs" := bigPairs [Some 1, None, Some 2] == [(2, 0), (2, 1)]

-- A name bound by a generator is not seen outside the brackets.
def shadow (x: Nat): List Nat := [for x in [1, 2] => x] ++ [x]

test "scope" := shadow 9 == [1, 2, 9]

-- Long comprehensions break at the qualifiers.
def nextInRow (cells: List Position): List (Pair Position Position) :=
  [ for cell in cells,
        other in cells,
        let gap := other.column - cell.column,
        if cell.row == other.row && cell.column < other.column && gap == 1 =>
    (cell, other) ]

test "nextInRow" :=
  nextInRow [{ row = 0, column = 0 }, { row = 0, column = 1 }, { row = 1, column = 0 }]
    == [({ row = 0, column = 0 }, { row = 0, column = 1 })]
