-- expect-error: E-TIME-BOUND
-- `@[time "double"]` makes `doubleTime` the time of `double` only when the
-- theorem states that `double`'s derived time (`1 + 1`: its own call and
-- one `+`) is at most it. A true theorem about something else declares
-- nothing: here `0 ≤ doubleTime n`, which would let a declared time claim
-- any count.

import Std (Nat)

def double (n: Nat): Nat := n + n

def doubleTime (n: Nat): Nat := 1

@[time "double"]
theorem doubleBound ∀ (n: Nat): 0 ≤ doubleTime n := arithmetic
