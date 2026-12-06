-- expect-error: E-AUTO-FALSE
-- A conjunction whose parts are decided only as written, one of them false:
-- false, not undecidable.
import Std (Nat)

def needs (k: Nat) [auto ok: Nat.pow 2 (Succ k) ≠ 0 ∧ 2 < 1]: Nat := k

def use (k: Nat): Nat := needs k
