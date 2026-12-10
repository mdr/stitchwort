-- expect-warning: L-GENERATOR-TO-LIST
-- A comprehension's generator reads a `NonEmptyList` through its `toList`
-- already, so `for x in xs.toList` is `for x in xs`, the same term: the lint
-- `generator-to-list` (a hint) says so, and its fix drops the `.toList`. Every
-- kind of generator, a pattern, a guard and a later generator
-- included.
import Std (List, Nat, NonEmptyList, Pair)

def doubled (xs: NonEmptyList Nat): List Nat := [for x in xs.toList => x * 2]

def pairs (xs: NonEmptyList Nat) (ys: List Nat): List (Pair Nat Nat) := [for x in xs.toList, y in ys => (x, y)]

def later (ys: List Nat) (xs: NonEmptyList Nat): List Nat := [for y in ys, x in xs.toList => x + y]

def firsts (xs: NonEmptyList (Pair Nat Nat)): List Nat := [for (a, _) in xs.toList => a]

def filtered (xs: NonEmptyList Nat): List Nat := [for x in xs.toList, if x > 1 => x]
