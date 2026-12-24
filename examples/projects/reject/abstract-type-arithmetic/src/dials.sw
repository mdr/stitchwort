namespace Dials

import Std (Nat)

abstract type Dial (highest: Nat) = {
  position: Nat,
  some: 0 < highest,
  ok: position ≤ highest
}

def Dial.at [highest: Nat] (d: Dial highest): Nat := d.position

-- At home, `arithmetic` reads the fields.
theorem Dial.someOf ∀ (n: Nat) (d: Dial n): 0 < n := arithmetic
