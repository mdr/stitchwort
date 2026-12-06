-- expect-warning: L-NONEMPTY-BRACKETS
-- A record `{ head = x, tail = [y, z] }` written where a `NonEmptyList` is
-- already expected, with a list literal as its tail, is the list literal `[x,
-- y, z]` (a list literal there builds a `NonEmptyList`, head first): the lint
-- `nonempty-brackets` (a hint) says so, and its fix writes it. Here the two
-- are the same term, so every hash is kept.
import Std (Nat, List, NonEmptyList)

def one (n: Nat): NonEmptyList Nat := { head = n, tail = [] }

def three (n: Nat): NonEmptyList Nat := { head = n, tail = [n + 1, n + 2] }

def swapped (n: Nat): NonEmptyList Nat := { tail = [n], head = n + 1 }

def spread (n: Nat) (rest: List Nat): NonEmptyList Nat := { head = n, tail = [..rest, n] }
