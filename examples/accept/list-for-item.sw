-- `for … => x` among a list literal's items joins in the comprehension's
-- results at that place (docs/proposals/collection-literals.md §5.4, stage 3):
-- `[a, for x in xs => f x, b]` is the spread `[a, ..[for x in xs => f x], b]`
-- written by hand, the same term, so each `…ByHand` definition has the same
-- hash as the one beside it. Alone in its brackets it is the comprehension
-- as before.
import Std (List, Nat, NonEmptyList, Set, Text)

def framed (xs: List Nat): List Nat := [0, for x in xs => x * 10, 99]

def framedByHand (xs: List Nat): List Nat := [0, ..[for x in xs => x * 10], 99]

test "framed" := framed [1, 2] == [0, 10, 20, 99] && framed [] == [0, 99]

-- Last, it is the tail of a `Cons` chain; first, it is joined to the rest.
def headed (xs: List Nat): List Nat := [0, for x in xs => x + 1]

def headedByHand (xs: List Nat): List Nat := [0, ..[for x in xs => x + 1]]

theorem headedEmpty: headed [] = [0] := byComputing

def tailed (xs: List Nat): List Nat := [for x in xs => x + 1, 0]

def tailedByHand (xs: List Nat): List Nat := [..[for x in xs => x + 1], 0]

-- Several generators, a filter and a `let`, as a lone comprehension has.
def pairs (n: Nat): List (Nat, Nat) := [(9, 9), for a in 0 ..< n, b in 0 ..< a, let s := a + b, if s % 2 = 1 => (a, b)]

def pairsByHand (n: Nat): List (Nat, Nat) :=
  [(9, 9), ..[for a in 0 ..< n, b in 0 ..< a, let s := a + b, if s % 2 = 1 => (a, b)]]

test "pairs" := pairs 3 == [(9, 9), (1, 0), (2, 1)]

-- A `Set` source is read through its `toList`, as in a lone comprehension.
def bumped (s: Set Nat): List Nat := [0, for x in s => x + 1, 100]

def bumpedByHand (s: Set Nat): List Nat := [0, ..[for x in s.toList => x + 1], 100]

test "bumped" := bumped (Set.fromList [3, 1, 3]) == [0, 2, 4, 100]

-- A spread as the item, and two `for` items beside guarded items and spreads.
def joined (rows: List (List Nat)) (c: Bool) (rest: List Nat): List Nat :=
  [for row in rows => ..row, if c => 7, ..rest, for row in rows, x in row.head => x]

def joinedByHand (rows: List (List Nat)) (c: Bool) (rest: List Nat): List Nat :=
  [..[for row in rows => ..row], ..(if c then [7] else []), ..rest, ..[for row in rows, x in row.head => x]]

test "joined" := joined [[1, 2], [], [3]] True [8] == [1, 2, 3, 7, 8, 1, 3]

-- Alone, it is the comprehension, the same term as before; with a trailing
-- comma too, since `[..xs]` is `xs`.
def alone (xs: List Nat): List Nat := [for x in xs => x + 1]

def aloneByHand (xs: List Nat): List Nat := xs.map (x => x + 1)

def aloneComma (xs: List Nat): List Nat := [for x in xs => x + 1,]

-- Where a `NonEmptyList` is expected, a `for` item counts as a spread: the
-- head is the first plain item.
def nonEmpty (xs: List Nat): NonEmptyList Nat := [for x in xs => x, 5]

test "nonEmpty" := nonEmpty [1] == [1, 5]

-- Broken over lines, one item a line.
def long (names: List Text): List Text := [
  "a first item long enough that the list doesn't fit on one line",
  for name in names => "hello, " ++ name,
  "and a last one"
]

test "long" :=
  long ["Ada"] == ["a first item long enough that the list doesn't fit on one line", "hello, Ada", "and a last one"]
