-- expect-error: E-ARITHMETIC
-- `arithmetic` knows `i.toNat < k` for `i: Fin k`, which doesn't give
-- `i.toNat < k - 1`.
import Std (Fin)

theorem tooSmall ∀ (k: Nat) (i: Fin k): i.toNat < k - 1 := arithmetic
