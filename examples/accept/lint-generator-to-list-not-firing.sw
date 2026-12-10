-- None of these is a generator over a `NonEmptyList`'s `toList`: one already
-- written without it, a `toList` outside a generator, a `Set`'s `toList`
-- (a generator takes a list there), and a program's own `toList`.
import Std (List, Nat, NonEmptyList, Set)

def written (xs: NonEmptyList Nat): List Nat := [for x in xs => x * 2]

def outside (xs: NonEmptyList Nat): List Nat := xs.toList.map (x => x * 2)

def ofSet (s: Set Nat): List Nat := [for x in s.toList => x * 2]

type Box = { items: List Nat }

def Box.toList (b: Box): List Nat := b.items

def own (b: Box): List Nat := [for x in b.toList => x * 2]
