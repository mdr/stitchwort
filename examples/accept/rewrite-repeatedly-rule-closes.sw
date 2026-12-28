-- A listed rule that is the hypothesis the call closes by isn't unused,
-- though it rewrote nothing: `k` is the goal once `square a` has computed,
-- and `byComputing` alone doesn't prove it. No warning.
import Std (Nat)

def square (n: Nat): Nat := n * n

theorem whole ∀ (a c: Nat) (f: Nat → Nat) (k: f (a * a) = c): f (square a) = c := rewrite repeatedly [k]

theorem part ∀ (a c: Nat) (f: Nat → Nat) (k: f (a * a) = c ∧ a = a): f (square a) = c := rewrite repeatedly [k.left]
