namespace Probe

import Std (Nat)

-- A hypothesis that asks for a fact about every number. Nobody can supply it.
-- `audit` can't make a proof to try, so it can't see that.
theorem allSmall ∀ (m: Nat) (h: ∀ (n: Nat) => n < 5): m = 7 :=
  let bad := h 5
  arithmetic
