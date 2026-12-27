-- expect-error: E-AUTO-STUCK
-- What `auto` can't prove of a range is named as it was written, not as the
-- thousand equations it computes to, and is found out at once (SW-8752).
import Std (List, Nat)

def small (n: Nat) [auto h: n ∈ 0 ..< 1000]: Nat := n

def pastEnd (n: Nat) (h: n < 1001): Nat := small n

theorem loaded: 1 < 2 := arithmetic
