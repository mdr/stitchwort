-- A fact that takes millions of steps to compute doesn't keep `cases then`
-- from a proof either: where `cases` goes on without it, so do the `byFacts`
-- and the `arithmetic` it is given (SW-9130).
import Std (Nat)

def slow: Nat → Nat
  | 0 => 1
  | Succ n => slow n + slow n

def pick (first: Bool) (n: Nat): Nat := if first then n + 1 else n + 2

theorem byTheFacts ∀ (x n: Nat) (first: Bool) (costly: slow 22 = x) (is: n = 3): pick first n > 3 := cases then byFacts

theorem byArithmetic ∀ (x n: Nat) (first: Bool) (costly: slow 22 = x) (is: n = 3): pick first n > 3 :=
  cases then arithmetic
