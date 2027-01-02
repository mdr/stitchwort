--| Right, and refused after 1 s: E-RESOURCE, unfolding `Nat.mul`.
--| With 18446744073709551616 in place of `2.pow 64` it checks.
import Std (Nat)

def same: Bool := (2.pow 64 - 1) * (2.pow 64 - 1) == 5
