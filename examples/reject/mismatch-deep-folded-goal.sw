-- expect-error: E-TYPE-MISMATCH
-- A goal whose calls compute at once, as far as anyone reads them:
-- `(count 2^128).length` unfolds `Succ` by `Succ` without end, and what a
-- read-back forces stays kept in the goal's calls. The scans a failed
-- comparison makes, and its message, read within a step limit and then
-- as written, rather than to the size limit each: they once kept about
-- 2 GB of the goal unfolded (SW-7007).
import Std (Eq, List, Nat)

def count: Nat → List Nat
  | Zero => []
  | Succ n => [n, ..count n]

theorem deep (h: (count 5).length = 0): (count 340282366920938463463374607431768211456).length = 0 :=
  h
