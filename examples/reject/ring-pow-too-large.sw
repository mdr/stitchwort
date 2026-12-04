-- expect-error: E-ALGEBRA
-- A power is multiplied out only up to the exponent 64, so `Mod.pow a 65` is
-- an unknown, and the message says so.
import Std (Mod)

theorem tooLarge ∀ [n: Nat] (a: Mod n): Mod.pow a 65 * a = Mod.pow a 66 := algebra
