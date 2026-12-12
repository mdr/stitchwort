-- Std lemmas that came out of AoC 2026 day 9's walk proofs and
-- `Aoc.Common`'s propagation proofs: the sizes of a map's key set, that the
-- smallest entry is what `get` finds and that a non-empty map has one, the two
-- directions between a set of size one and a set holding only one key, a
-- filter that keeps the size, and a `Set.any` that holds having a witness.

import Std (Bool, List, Map, Nat, Ord, Set)

theorem lengthMapValues ∀ (entries: List (Nat, Nat)):
    List.length (Map.Spec.mapValues (value => value + 1) entries) = List.length entries :=
  Map.Spec.lengthMapValues (value => value + 1) entries

theorem keySetSize: (Map.fromList [(1, 10), (2, 20)]: Map Nat Nat).keySet.size = 2 :=
  Map.keySetSize (Map.fromList [(1, 10), (2, 20)])

theorem minGet ∀ [auto ord: Ord k] (m: Map k Nat) (key: k) (value: Nat)
    (least: m.min = Some (key, value)):
    m.get key = Some value :=
  Map.minGet m key value least

theorem minSome ∀ [auto ord: Ord k] (m: Map k Nat) (key: k)
    (there: key ∈ m):
    ∃ (least: k) (found: Nat) => m.min = Some (least, found) :=
  Map.minSome m key there

theorem sizeOneOnly ∀ [auto ord: Ord k] (s: Set k) (key other: k)
    (one: s.size = 1)
    (held: key ∈ s)
    (otherHeld: other ∈ s):
    other = key :=
  Set.sizeOneOnly s key other one held otherHeld

theorem sizeOneOf ∀ [auto ord: Ord k] (s: Set k) (key: k)
    (held: key ∈ s)
    (only: ∀ (other ∈ s) => other = key):
    s.size = 1 :=
  Set.sizeOneOf s key held only

theorem filterSizeKeeps ∀ [auto ord: Ord k] (s: Set k) (p: k → Bool) (key: k)
    (same: (s.filter p).size = s.size)
    (held: key ∈ s):
    p key = True :=
  Set.filterSizeKeeps s p key same held

theorem anyHeld ∀ [auto ord: Ord k] (s: Set k) (p: k → Bool) (held: s.any p = True): ∃ (x ∈ s) => p x = True :=
  Set.anyHeld s p held

theorem eqIff ∀ (a b: Bool): (a == b) = True ↔ (a = True ↔ b = True) := Bool.eqIff a b
