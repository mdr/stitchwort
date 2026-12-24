-- expect-error: E-REFL
-- The test is known, so the `if` is its first branch, which isn't `None`.
type Span = { low: Nat, high: Nat, ok: low ≤ high }

def Span.read (low high: Nat): Option Span := if ok: low ≤ high then Some { low, high, ok } else None

theorem neverRead ∀ (low high: Nat) (ok: low ≤ high): Span.read low high = None := rewrite ok
