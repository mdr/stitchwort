-- expect-error: E-ALGEBRA
-- An exponent that isn't a number (here a variable) makes the power an
-- unknown, so `a ^ (k + 1)` is not `a * a ^ k`.
import Std (Mod)

theorem notLiteral ∀ [n: Nat] (a: Mod n) (k: Nat): Mod.pow a (k + 1) = a * Mod.pow a k := algebra
