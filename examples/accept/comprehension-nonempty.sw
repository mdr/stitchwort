-- A comprehension's generator takes a `NonEmptyList` as well as a `List`:
-- it goes through the items as if `.toList` had been written, and the
-- comprehension is still a `List` (docs/syntax.md, "List comprehensions").
import Std (List, Nat, Map, NonEmptyList, Option, Pair)

-- The same term as writing `.toList`, so each `…ByHand` definition has the
-- same hash as the comprehension beside it.
def doubled (xs: NonEmptyList Nat): List Nat := [for x in xs => x * 2]

def doubledByHand (xs: NonEmptyList Nat): List Nat := [for x in xs.toList => x * 2]

test "doubled" := doubled [1, 2, 3] == [2, 4, 6]

-- Grouped values are `NonEmptyList`s: a later generator walks each group.
def pairsInGroups (groups: Map Nat (NonEmptyList Nat)): List (Pair Nat Nat) :=
  [for (key, group) in groups.toList, item in group, if item != key => (key, item)]

def pairsInGroupsByHand (groups: Map Nat (NonEmptyList Nat)): List (Pair Nat Nat) :=
  [for (key, group) in groups.toList, item in group.toList, if item != key => (key, item)]

test "groups" := pairsInGroups ([1, 12, 2, 13].groupBy (n => n % 10)) == [(2, 12), (3, 13)]

-- As the first generator, with `some`, and with a spread result.
def presentPairs (items: NonEmptyList (Option Nat)): List (Pair Nat Nat) :=
  [for some (Some x) in items, y in 0 ..< x => (x, y)]

test "present" := presentPairs [Some 2, None, Some 1] == [(2, 0), (2, 1), (1, 0)]

def both (spans: NonEmptyList (Pair Nat Nat)): List Nat := [for (start, stop) in spans => ..[start, stop]]

test "spread" := both [(1, 2), (3, 4)] == [1, 2, 3, 4]

-- A type defined as a `NonEmptyList` is seen through.
type Group = NonEmptyList Nat

def total (group: Group): List Nat := [for x in group, if x > 1 => x]

test "seen through" := total [1, 2, 3] == [2, 3]
