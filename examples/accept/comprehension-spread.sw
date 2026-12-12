-- A spread as a comprehension's result, `[for row in rows => ..row]`, joins
-- each result's elements in: the last generator is a `flatMap`, as the
-- earlier ones are, and a combination a guard or `some` drops gives `[]`
-- (docs/syntax.md, "List comprehensions").
import Std (List, Nat, Option)

-- The comprehension and the calls by hand are the same term, so each
-- `…ByHand` definition has the same hash as the comprehension beside it.
def joined (rows: List (List Nat)): List Nat := [for row in rows => ..row]

def joinedByHand (rows: List (List Nat)): List Nat := rows.flatMap (row => row)

test "joined" := joined [[1, 2], [], [3]] == [1, 2, 3]

-- Two results for each pair.
def both (xs ys: List Nat): List Nat := [for a in xs, b in ys => ..[a, b]]

def bothByHand (xs ys: List Nat): List Nat := xs.flatMap (a => ys.flatMap (b => [a, b]))

test "both" := both [1, 2] [10] == [1, 10, 2, 10]

-- A guard on the last generator gives `[]` where it fails.
def bigTwice (xs: List Nat): List Nat := [for x in xs, if x > 1 => ..[x, x]]

def bigTwiceByHand (xs: List Nat): List Nat := xs.flatMap (x => if x > 1 then [x, x] else [])

test "bigTwice" := bigTwice [1, 2, 3] == [2, 2, 3, 3]

-- So does `some` on the last generator, with its guard.
def presentTwice (items: List (Option Nat)): List Nat := [for some (Some x) in items, if x > 1 => ..[x, x]]

def presentTwiceByHand (items: List (Option Nat)): List Nat :=
  items.flatMap (match
    | Some x if x > 1 => [x, x]
    | _ => [])

test "presentTwice" := presentTwice [Some 1, None, Some 2] == [2, 2]

-- `let` and an earlier generator, as without the spread.
def ranges (xs: List Nat): List Nat := [for x in xs, let top := x + 1, y in [x, top] => ..0 ..< y]

def rangesByHand (xs: List Nat): List Nat := xs.flatMap (x => let top := x + 1; [x, top].flatMap (y => 0 ..< y))

test "ranges" := ranges [1] == [0, 0, 1]
