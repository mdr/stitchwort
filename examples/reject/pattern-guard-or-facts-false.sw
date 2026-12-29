-- expect-error: E-ARITHMETIC
-- Below a guard `n >= limit || skip == 3`, `n` is less than `limit`, and no
-- more: it needn't be two less.
import Std (Nat)

def gap (from to: Nat) (below: from < to): Nat := to - from

def left (limit skip: Nat): Nat → Nat
  | n if n >= limit || skip == 3 => 0
  | n => gap (n + 1) limit arithmetic
