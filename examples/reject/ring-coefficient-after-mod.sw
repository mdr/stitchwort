-- expect-error: E-ALGEBRA
-- A coefficient goes before its hypothesis, at a commutative ring's type too.
import Std (Mod)

theorem afterwards ∀ (a b: Mod 7) (h: a = b): 2 * a = 2 * b := algebra [h * 2]
