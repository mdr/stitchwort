-- expect-error: E-ARITHMETIC
-- A remainder is less than an unknown divisor only where that isn't 0, which
-- nothing here says: `a % 0` is `a`. The message writes the remainder as
-- `a % p`, not as the subtraction it is read as.
import Std (Nat)

theorem lessThanDivisor ∀ (a p: Nat): a % p ≤ p := arithmetic
