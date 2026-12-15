-- expect-error: E-TYPE-MISMATCH
-- A goal whose calls compute at once, as far as anyone reads them:
-- `(count 2^128).length` unfolds `Succ` by `Succ` without end, and what a
-- read-back forces stays kept in the goal's calls. The `rewrite`'s folded
-- read-backs of the goal stop within a step limit and write the calls as
-- written, rather than going to the size limit each: they once kept about
-- 2 GB of the goal unfolded (SW-7013).
import Std (Eq, List, Nat)

def count: Nat → List Nat
  | Zero => []
  | Succ n => [n, ..count n]

theorem inGoal ∀ (a: Nat)
    (e: a = 0)
    (h: (count 5).length = 0):
    (count 340282366920938463463374607431768211456).length = a :=
  rewrite e then h
