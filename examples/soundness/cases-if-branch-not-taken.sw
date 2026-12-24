-- expect-error: E-CASES

import Std (Nat)

type Span = { low: Nat, high: Nat, ok: low ≤ high }

def Span.read (low high: Nat): Option Span := if ok: low ≤ high then Some { low, high, ok } else None

-- With `ok: low ≤ high` in scope, `Span.read low high = None` can't happen,
-- and `cases` closes a goal from it by going into the `if`. This hypothesis
-- reads the other way round, `Span.read high low`, which `ok` says nothing
-- about: `low = 0`, `high = 1` gives `None`, so nothing here is impossible.
theorem otherOrder ∀ (low high: Nat) (ok: low ≤ high) (none: Span.read high low = None): Void := cases
