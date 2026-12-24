-- expect-error: E-REWRITE-MOTIVE
-- The first `ok` takes the `if` to its branch. The test is then only left
-- inside the proof the branch was given, so the second has nothing to
-- rewrite, and the message says so.
type Span = { low: Nat, high: Nat, ok: low ≤ high }

def Span.read (low high: Nat): Option Span := if ok: low ≤ high then Some { low, high, ok } else None

theorem twice ∀ (low high: Nat) (ok: low ≤ high): Span.read low high = Some { low, high, ok } := rewrite ok, ok
