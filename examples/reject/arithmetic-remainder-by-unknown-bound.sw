-- expect-error: E-ARITHMETIC
-- That a remainder is less than an unknown divisor isn't something
-- `arithmetic` knows, since the divisor may be 0. The message writes the
-- remainder as `a % p`, not as the subtraction it is read as.
import Std (Nat)

theorem lessThanDivisor ∀ (a p: Nat): a % p ≤ p := arithmetic
