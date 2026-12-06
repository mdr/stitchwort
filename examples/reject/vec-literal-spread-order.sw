-- expect-error: E-VEC-LENGTH
-- `[..u, ..v]` has length `n + m`, which is `m + n` only by `Nat.addComm`:
-- lengths are compared by computing.
import Std (Vec)

def joined (u: Vec Nat n) (v: Vec Nat m): Vec Nat (m + n) := [..u, ..v]
