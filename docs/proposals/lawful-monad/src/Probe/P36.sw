namespace Probe.P36

import Std (Ord, Option)

-- Known-instance projection today, on a real interface: what does the goal show?
theorem shown ∀ (x y: Nat): Ord.compare x y = Less := ?

theorem shownGeneric ∀ [auto ord: Ord a] (x y: a): Ord.compare x y = Less := ?
