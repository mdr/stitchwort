-- expect-warning: L-NONEMPTY-BRACKETS
-- `NonEmptyList.singleton x`, written where a `NonEmptyList` is already
-- expected, is the list literal `[x]` (a list literal there builds one): the
-- lint `nonempty-brackets` (a hint) says so, and its fix writes it, as the same
-- term.
import Std (List, Nat, Map, NonEmptyList)

def one (n: Nat): NonEmptyList Nat := NonEmptyList.singleton n

def sum (n: Nat): NonEmptyList Nat := NonEmptyList.singleton (n + 1)

def pair (n: Nat): NonEmptyList (Nat, Nat) := NonEmptyList.singleton (n, n)

def grouped (m: Map Nat (NonEmptyList Nat)) (key x: Nat): Map Nat (NonEmptyList Nat) :=
  Map.insertWith m key (NonEmptyList.singleton x) NonEmptyList.append
