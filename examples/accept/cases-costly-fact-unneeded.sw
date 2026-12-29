-- A fact that takes millions of steps to compute, and that the goal has
-- nothing to do with, doesn't keep `cases` from the proof: where reading the
-- facts takes all its steps, it goes on without the costly ones.
import Std (List, Nat)

def slow: Nat -> Nat
  | 0 => 1
  | Succ n => slow n + slow n

theorem split ∀ (x: Nat) (costly: slow 22 = x) (b: Bool): (b && True) = b := cases

-- The other facts are still read, in every case.
theorem otherFacts ∀ (x: Nat) (costly: slow 22 = x) (b c: Bool) (both: (b && c) = True): b = True := cases
