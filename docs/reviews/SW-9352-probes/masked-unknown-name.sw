-- A neighbour: an unknown name in the same place is reported as it should be.
import Std (List, Nat)
def both (x: Nat): (Nat, Nat) := (x, x + 1)
def sum (x: Nat): Nat :=
  let (a, b) := both x
  a + b
theorem total ∀ (x n: Nat) (is: sum x = n): n = x + (x + 1) := match pair: both x with
  | (a, b) => rewrite pair at is then noSuchName
