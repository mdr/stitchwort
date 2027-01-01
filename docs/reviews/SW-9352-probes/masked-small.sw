-- The mistake is the last line: a number where a proof is wanted. What is
-- reported is the `rewrite` above it, which is right: with `?` there, it checks.
import Std (List, Nat)
def both (x: Nat): (Nat, Nat) := (x, x + 1)
def sum (x: Nat): Nat :=
  let (a, b) := both x
  a + b
theorem total ∀ (x n: Nat) (is: sum x = n): n = x + (x + 1) := match pair: both x with
  | (a, b) => rewrite pair at is then (3: Nat)
