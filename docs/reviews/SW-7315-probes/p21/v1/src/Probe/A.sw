namespace Probe.A

import Std (Nat)
import Probe.B (gapB)

def per (n d: Nat) [auto ok: d ≠ 0]: Nat := n / d

theorem viaPer ∀ (n d: Nat) (big: 2 * d > 4): n = n :=
  let q := per n d
  byComputing

theorem gapPositive ∀ (low high: Nat) (below: low < high): 0 < high - low := arithmetic
