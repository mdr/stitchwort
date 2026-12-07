-- expect-error: E-REFL

import Std (Nat)

-- `m ≤ m` on a variable doesn't compute, so `byComputing` can't prove it.
theorem leSelf ∀ (m: Nat): m ≤ m := byComputing
