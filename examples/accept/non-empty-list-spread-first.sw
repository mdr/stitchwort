import Std (NonEmptyList)

-- A `NonEmptyList` literal whose first item is a spread, or a guarded item,
-- needs `NonEmptyList.prependList`, which this file never names.

def spreadFirst (xs: List Nat): NonEmptyList Nat := [..xs, 1]

def guardedFirst (c: Bool): NonEmptyList Nat := [if c => 0, 1]
