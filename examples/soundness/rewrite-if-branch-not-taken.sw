-- expect-error: E-REFL

import Std (Nat)

type Span = { low: Nat, high: Nat, ok: low ≤ high }

def Span.read (low high: Nat): Option Span := if ok: low ≤ high then Some { low, high, ok } else None

-- `rewrite ok` takes the `if ok: low ≤ high` to its `then` branch, whose
-- record keeps a proof of the test. That step gives `Some …`, never the
-- other branch's `None`.
theorem readNothing ∀ (low high: Nat) (ok: low ≤ high): Span.read low high = None := rewrite ok
