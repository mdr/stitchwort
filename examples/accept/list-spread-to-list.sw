-- `..e` in a list literal, and a comprehension's source, take any container
-- whose type has a `ToList` instance, read as the list of its items: the
-- library's `Option`, `NonEmptyList`, `Set`, `Map` (as pairs) and the rest,
-- and a type of your own once it declares one (docs/syntax.md, "List spreads").
import Std (Map, NonEmptyList, Set)

def withMiddle (o: Option Nat): List Nat := [0, ..o, 9]

def sorted (s: Set Nat): List Nat := [..s]

def entries (m: Map Nat Text): List (Nat, Text) := [..m, (9, "z")]

def flat (rings: NonEmptyList Nat): List Nat := [..rings, 0]

test "an option spreads its value" := withMiddle (Some 4) == [0, 4, 9]
test "or nothing" := withMiddle None == [0, 9]
test "a set spreads in order" := sorted (Set.fromList [3, 1, 2]) == [1, 2, 3]
test "a map spreads its pairs" := entries (Map.fromList [(2, "b"), (1, "a")]) == [(1, "a"), (2, "b"), (9, "z")]
test "a non-empty list into a list" := flat [1, 2] == [1, 2, 0]

-- Where a `NonEmptyList` is expected, a literal with a `NonEmptyList` spread
-- builds one, since it can't be empty whatever else it holds: AoC 2026
-- day 6's `[..rings, inner]`.
def addRing (rings: NonEmptyList (List Nat)) (inner: List Nat): NonEmptyList (List Nat) := [..rings, inner]

def around (xs: List Nat) (n: NonEmptyList Nat) (ys: List Nat): NonEmptyList Nat := [..xs, ..n, ..ys]

def same (n: NonEmptyList Nat): NonEmptyList Nat := [..n]

test "one more ring" := (addRing [[1], [2]] [3]).toList == [[1], [2], [3]]
test "spreads around it" := (around [0] [1, 2] [3]).toList == [0, 1, 2, 3]
test "alone" := (same [5]).head == 5

-- A comprehension reads a set, a map or an option as it would spread it.
def doubled (s: Set Nat): List Nat := [for x in s => x * 2]

def names (m: Map Nat Text): List Text := [for (_, name) in m => name]

test "over a set" := doubled (Set.fromList [2, 1, 2]) == [2, 4]
test "over a map" := names (Map.fromList [(2, "b"), (1, "a")]) == ["a", "b"]

-- A type of your own spreads once it has an instance.
type Span = { low: Nat, high: Nat }

instance Span.instToList: ToList Span Nat := { toList = s => s.low ..< s.high }

def withEnds (s: Span): List Nat := [..s, s.high]

def evens (s: Span): List Nat := [for x in s, if x % 2 == 0 => x]

test "a user type" := withEnds { low = 2, high = 5 } == [2, 3, 4, 5]
test "read by a comprehension" := evens { low = 1, high = 7 } == [2, 4, 6]

-- Generic code spreads through the dictionary in scope.
def prefixed [auto d: ToList c Nat] (xs: c): List Nat := [0, ..xs]

test "generic" := prefixed (Set.fromList [2, 1]) == [0, 1, 2]

-- At a library type the spread is that type's own `toList`, the term written
-- by hand, so the hash snapshot records the same hash for each pair.
def spreadOption (o: Option Nat): List Nat := [..o, 1]

def spreadOptionByHand (o: Option Nat): List Nat := [..o.toList, 1]

def sourceSet (s: Set Nat): List Nat := [for x in s => x + 1]

def sourceSetByHand (s: Set Nat): List Nat := [for x in s.toList => x + 1]

theorem spreadIsToList ∀ (s: Set Nat): [..s] = s.toList := byComputing
