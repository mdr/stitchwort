-- A proof by computation whose side recurses two million calls deep:
-- `count 2000000` keeps a `Succ` waiting on each call when computed
-- strictly, past the evaluator's limit on pending frames. Compared lazily,
-- one `Succ` at a time against the number, it needs none, and the kernel
-- checks it that way when the strict route runs out (SW-4896).
import Std (Eq, Nat)

def count: Nat → Nat
  | Zero => Zero
  | Succ n => Succ (count n)

theorem countDeep: count 2000000 = 2000000 := byComputing
