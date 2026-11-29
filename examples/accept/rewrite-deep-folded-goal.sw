-- A goal whose calls compute at once, because their arguments are known,
-- can read back as written far deeper than it computes: `(count 50000).length`
-- is a list of 50,000 cells inside `List.length`, though it computes to
-- `50000`. The search over the goal as written walks that list on the
-- stack, so a goal this deep is left to the usual search, over what it
-- computes to. It used to end in `E-RESOURCE`, "nested too deeply for the
-- elaborator", in a hypothesis and in the goal alike (SW-1691).
import Std (Eq, List, Nat)

def count: Nat → List Nat
  | Zero => []
  | Succ n => [n, ..count n]

theorem atHypothesis ∀ (a: Nat) (e: a = 0) (h: (count 50000).length = a): (count 50000).length = 0 :=
  rewrite e at h then h

theorem inGoal ∀ (a: Nat) (e: a = 0) (h: (count 50000).length = 0): (count 50000).length = a := rewrite e then h
