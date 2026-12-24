-- expect-error: E-REWRITE-NOTHING

import Std (Nat)

type Span = { low: Nat, high: Nat, ok: low ≤ high }

def Span.read (low high: Nat): Option Span := if ok: low ≤ high then Some { low, high, ok } else None

-- `over` says the test `low <= high` is `False`. The goal's `if` tests
-- `high <= low`, another test: `rewrite` must not take the one for the
-- other, however alike they look. With `low = 1`, `high = 0` the statement
-- is false.
theorem readOtherWay ∀ (low high: Nat) (over: (low <= high) = False): Span.read high low = None := rewrite over
