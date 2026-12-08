-- expect-warning: L-TO-SET-TO-LIST
-- A list turned into a set and straight back, in each spelling: `toSet.toList`
-- sorts the list and removes its duplicates, where `List.unique` keeps each
-- element once in the order it first appears. The lint `to-set-to-list` (a
-- hint) says so, and offers no fix: the orders differ.
import Std (List, Nat)

def dotted (numbers: List Nat): List Nat := numbers.toSet.toList

def piped (numbers: List Nat): List Nat := numbers |> .toSet |> .toList

def bracketed (numbers: List Nat): List Nat := (numbers.toSet).toList
