-- expect-error: E-ARITHMETIC
-- What `arithmetic` says of products with a number in a factor that don't fit:
-- the model has the multiple right (SW-9129).
import Std (Nat)

theorem threeForTwo ∀ (p q r: Nat) (is: q * (2 * p) = r): 3 * (q * p) = r := arithmetic
