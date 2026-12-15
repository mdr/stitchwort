-- expect-error: E-ARITHMETIC
-- `Nat` subtraction stops at 0, so `total - (total - target)` is `target`
-- only when `target ≤ total`. The note names that missing fact instead of
-- saying the two subtractions "differ only in" their arguments.
import Std (Nat)

theorem priceMatch (total target: Nat): total - (total - target) = target := arithmetic
