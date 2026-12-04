-- expect-error: E-ALGEBRA
-- `(a + b)²` isn't `a² + b²` in every `Mod n`: the message shows both normal
-- forms and that the left side has `2 * a * b` more.
import Std (Mod)

theorem freshmansDream ∀ [n: Nat] (a b: Mod n): (a + b) * (a + b) = a * a + b * b := algebra
