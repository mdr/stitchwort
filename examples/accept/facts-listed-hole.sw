-- expect-warning: L-FACTS-UNUSED
-- SW-8302: a listed term whose `_` nothing would settle is passed over for
-- another that proves the goal.

import Std (Nat)

theorem loose ∀ (x n: Nat) (h: 5 ≤ n): 3 ≤ n := arithmetic

theorem tight ∀ (n: Nat) (h: 5 ≤ n): 3 ≤ n := arithmetic

theorem other ∀ (n: Nat) (h: 5 ≤ n): 3 ≤ n := byFacts [loose _, tight]
