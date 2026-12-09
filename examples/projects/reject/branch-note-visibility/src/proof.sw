namespace Proof

import Std (List, Option, Bool, Pair)

theorem picked ∀ (state: Pair Nat Bool): List.maxUniqueByResult state = Some state.fst := byComputing
