-- Std lemmas that came out of AoC 2026 day 9's repair proofs: the two
-- directions between a key found at no value and a key that isn't in a map,
-- what a union's lookup says about its sides, and removing a key from a set.

import Std (Bool, Map, Nat, Ord, Set)

theorem getNoneOfNotMem ∀ [auto ord: Ord k] (m: Map k Nat) (key: k) (missing: key ∉ m): Map.get m key = None :=
  Map.getNoneOfNotMem m key missing

theorem notMemOfGetNone ∀ [auto ord: Ord k] (m: Map k Nat) (key: k) (missing: Map.get m key = None): key ∉ m :=
  Map.notMemOfGetNone m key missing

theorem getUnionLeft ∀ [auto ord: Ord k] (a b: Map k Nat) (key: k) (value: Nat)
    (found: Map.get a key = Some value):
    Map.get (Map.union a b) key = Some value :=
  Map.getUnionLeft a b key value found

theorem getUnionRight ∀ [auto ord: Ord k] (a b: Map k Nat) (key: k) (value: Nat)
    (missing: Map.get a key = None)
    (found: Map.get b key = Some value):
    Map.get (Map.union a b) key = Some value :=
  Map.getUnionRight a b key value missing found

theorem getUnionElim ∀ [auto ord: Ord k] (a b: Map k Nat) (key: k) (value: Nat)
    (found: Map.get (Map.union a b) key = Some value):
    Map.get a key = Some value ∨ Map.get b key = Some value :=
  Map.getUnionElim a b key value found

theorem memRemoveOfMem ∀ [auto ord: Ord k] (s: Set k) (key other: k)
    (ne: other ≠ key)
    (there: other ∈ s):
    other ∈ Set.remove s key :=
  Set.memRemoveOfMem s key other ne there

theorem notMemRemove ∀ [auto ord: Ord k] (s: Set k) (key other: k) (missing: other ∉ s): other ∉ Set.remove s key :=
  Set.notMemRemove s key other missing

theorem subsetRemove ∀ [auto ord: Ord k] (s t: Set k) (key other: k)
    (within: s ⊆ t)
    (held: other ∈ Set.remove s key):
    other ∈ Set.remove t key :=
  Set.subsetRemove s t key other within held
