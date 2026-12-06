-- `[for … => result]` builds a list from others. Each `x in xs` takes the
-- elements of a list in turn, the first generator slowest, and the result
-- is written once for every combination. A range needs no brackets.
import Std (List, Pair, Set)

type Position = { row: Nat, column: Nat }

def grid (height width: Nat): List Position := [for row in 0 ..< height, column in 0 ..< width => { row, column }]

test "the grid" :=
  grid 2 2 == [{ row = 0, column = 0 }, { row = 0, column = 1 }, { row = 1, column = 0 }, { row = 1, column = 1 }]

-- `if` keeps a combination only when it holds, and `let` names a value for
-- what follows. A later generator may use the names before it.
def pythagorean (limit: Nat): List (Nat, Nat, Nat) :=
  [for a in 1 ..= limit, b in a ..= limit, let sum := a * a + b * b, c in b ..= limit, if c * c == sum => (a, b, c)]

test "right triangles" := pythagorean 13 == [(3, 4, 5), (5, 12, 13), (6, 8, 10)]

-- `some` keeps only the elements a pattern matches.
def present (items: List (Option Nat)): List Nat := [for some (Some x) in items => x]

test "present" := present [Some 1, None, Some 3] == [1, 3]

-- A source, or a spread, may be any container with a `ToList` instance: a
-- set, an option, a map's pairs, a non-empty list.
def scores (best: Set Nat) (bonus: Option Nat): List Nat := [for s in best => s * 10] ++ [..bonus]

test "scores" := scores (Set.fromList [2, 1]) (Some 5) == [10, 20, 5]

-- A spread as the result joins each result's elements in.
def bothEnds (spans: List (Nat, Nat)): List Nat := [for (start, stop) in spans => ..[start, stop]]

test "both ends" := bothEnds [(1, 3), (5, 8)] == [1, 3, 5, 8]

-- It is only a shorter way to write `flatMap`, `map` and `filterMap`: this
-- is the same term as `(0 ..< n).flatMap (a => (0 ..< a).map (b => (a, b)))`,
-- so the list functions' theorems apply to it directly.
def below (n: Nat): List (Nat, Nat) := [for a in 0 ..< n, b in 0 ..< a => (a, b)]

theorem belowIsFlatMap ∀ (n: Nat): below n = (0 ..< n).flatMap (a => (0 ..< a).map (b => (a, b))) := byComputing

-- Among other items, `if c => x` is an item that's there only when `c`
-- holds: the same term as the spread `..(if c then [x] else [])`.
def greeting (name: Text) (formal: Bool): List Text := [if formal => "Dear", name, if !formal => "!"]

test "greetings" := greeting "Ada" True == ["Dear", "Ada"] && greeting "Ada" False == ["Ada", "!"]

-- A `for` can be one item among others too: its results are joined in at
-- that place, the same term as the spread `..[for x in xs => x * x]`.
def squaresFramed (xs: List Nat): List Nat := [0, for x in xs => x * x, 100]

test "framed" := squaresFramed [2, 3] == [0, 4, 9, 100]
