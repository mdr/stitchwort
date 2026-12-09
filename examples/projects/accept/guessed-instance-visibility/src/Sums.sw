-- `DecEq.trueOfNe (same => …)` against `(a + a != n) = True` guesses the
-- instance from the expected type. Only instances this namespace can see are
-- tried (its own, its dependencies', the library files it reaches), so
-- `Aside`'s, checked earlier in the same run, isn't: whether this checks
-- doesn't depend on what else the run checked.
namespace Sums

import Std (DecEq)

theorem sumsDiffer ∀ (a b n: Nat) (differ: a ≠ b) (total: a + b = n): ((a + a != n): Bool) = True :=
  DecEq.trueOfNe (same => differ (arithmetic))
