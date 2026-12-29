-- expect-error: E-ARITHMETIC
import Std (List, Nat)

theorem wrong ∀ (xs: List Nat) (r: Nat) (is: 1000000 * xs.length = r): xs.length * 1000001 = r := arithmetic
