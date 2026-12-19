namespace Probe.A

import Std (Nat)
import Probe.B (gapB)

def per (n d: Nat) [auto ok: d ≠ 0]: Nat := n / d

def quotientPastTwice (n d: Nat) (big: 2 * d > 4): Nat := per n d

theorem gapPositive ∀ (low high: Nat) (below: low < high): 0 < high - low := arithmetic
