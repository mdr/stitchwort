namespace Use

import Std (Nat)
import Dials (Dial)

type Panel (n: Nat) = { dial: Dial n, count: Nat, few: count ≤ 3 }

theorem leak ∀ (n: Nat) (p: Panel n): 0 < n := arithmetic
