-- A case says that the test of `name ∈ names` is `True`, and so proves it: the
-- list isn't taken apart for it. (SW-9357)
import Std (List, Nat, Text)

def objections (name: Text) (names: List Text) (day: Nat) (away: List Nat): List Nat :=
  [if name ∉ names => 1, if day ∈ away => 2]

theorem known ∀ (name: Text) (names: List Text) (day: Nat)
    (away: List Nat) (none: (objections name names day away).isEmpty):
    name ∈ names :=
  cases
