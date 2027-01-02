-- No other `_` would fit what is expected, so nothing is said of it (SW-9416).
-- expect-error: E-TYPE-MISMATCH
import Std (Nat)

theorem kept ∀ (p: Nat → Prop) (n: Nat) (one: p n): p n := one

theorem wrong ∀ (n: Nat) (one: n = 0): n = 1 := kept (k => k = 0) _ one
