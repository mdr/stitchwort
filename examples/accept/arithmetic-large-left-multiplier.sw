-- A number over 1000 on the left of something computed, a sum or a product
-- of unknowns, is read the same way: `k * t` computes to `k` copies of `t`
-- added up, and the copies past 1000 are read as sums around `1000 * t`
-- (SW-5680: the product was refused as too large while the sum was
-- accepted). A folded `k * x`, for a variable `x`, is read as `x * k` past
-- 1000 (`arithmetic-very-large-multiplier.sw`).
import Std (Nat)

theorem sum ∀ (x y: Nat): 1001 * (x + y) = (x + y) * 1001 := arithmetic

theorem product ∀ (x y: Nat): 1001 * (x * y) = (x * y) * 1001 := arithmetic

theorem productFact ∀ (x y t: Nat) (h: t ≤ 2500 * (x * y)): t ≤ (x * y) * 2500 := arithmetic [h]

theorem sumFact ∀ (x y t: Nat) (h: t ≤ 2500 * (x + y)): t ≤ (x + y) * 2500 := arithmetic [h]
