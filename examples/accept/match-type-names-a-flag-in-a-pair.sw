-- A pair whose second part has a type that a `Bool` decides: `Reading True` is
-- a number and `Reading False` a text. `readings` is for any type decided so,
-- and its `match` makes a pair of another type in each alternative, so the
-- type of the pair depends on `known`.

import Std (Bool, Nat, Pair, Text)

def Reading (known: Bool): Type := match known with
  | True => Nat
  | False => Text

def read (known: Bool): Reading known := match known with
  | True => 7
  | False => "unknown"

def first [a: Type] (pair: Pair Nat a): Nat := pair.fst

def readings [reading: Bool → Type] (take: (known: Bool) → reading known) (known: Bool): Nat :=
  first
    (match known with
      | True => (1, take True)
      | False => (2, take False))

test "the first parts" := readings [reading := Reading] read True == 1 && readings [reading := Reading] read False == 2
