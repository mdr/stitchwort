-- `ToList` (the prelude's): a container as the list of its items, the item
-- type decided by the container.

import Std (Map, Set)

def items [auto d: ToList c item] (xs: c): List item := ToList.toList xs

def count [auto d: ToList c item] (xs: c): Nat := (ToList.toList xs).length

def total [auto d: ToList c Nat] (xs: c): Nat := (ToList.toList xs).sum

test "option" := items (Some 3) == [3]
test "none" := count (None: Option Nat) == 0
test "list" := items [1, 2] == [1, 2]
test "set" := items (Set.fromList [3, 1, 2]) == [1, 2, 3]
test "set total" := total (Set.fromList [3, 1, 2]) == 6
test "map pairs" := items (Map.fromList [(2, "b"), (1, "a")]) == [(1, "a"), (2, "b")]
test "map item types" := (items (Map.fromList [(1, "a")])).map (.snd) == ["a"]
test "array" := total [4, 5].toArray == 9
test "bag" := items [2, 1, 2].toBag == [1, 2, 2]

-- At a known container the method is the type's own function.
theorem sameAsTypesToList ∀ (o: Option Nat): ToList.toList o = o.toList := byComputing

theorem sameForSet ∀ (s: Set Nat): ToList.toList s = s.toList := byComputing

-- The hash snapshot records both: at a known instance the method stays a
-- projection from the instance, so the two hashes differ (the equality above
-- holds by computing, not by identical terms).
def viaClass (o: Option Nat): List Nat := ToList.toList o

def direct (o: Option Nat): List Nat := o.toList
