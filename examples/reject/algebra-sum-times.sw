-- expect-error: E-RESOURCE
-- A product is computed by its first factor, here a million steps; the note
-- says so and how to write it (SW-3874). With the sum second it checks
-- (`examples/accept/rewrite-folded-constant.sw`).
namespace AlgebraSumTimes

import Std (Nat)

theorem spread ∀ (x y: Nat): (x + 1000000) * y = x * y + y * 1000000 := algebra
