-- `to-set-to-list` fires only when a list goes into the library's `Set` and
-- straight back out: a set used in between, a set that was not made from a
-- list, and a user's own `toSet` and `toList` are left alone.
import Std (List, Nat, Set)

type Mine = { items: List Nat }

def Mine.toSet (mine: Mine): Set Nat := mine.items.toSet

def Mine.toList (mine: Mine): List Nat := mine.items

def own (mine: Mine): List Nat := mine.toSet.toList

def inserted (numbers: List Nat): List Nat := numbers.toSet.insert 3 |> .toList

def existing (set: Set Nat): List Nat := set.toList

def uniqueFirst (numbers: List Nat): List Nat := numbers.unique
