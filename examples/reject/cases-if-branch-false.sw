-- expect-error: E-CASES
-- `cases` takes the `if` to its branch, which differs from the right side in
-- `low`. The goal it reports shows the branch's proof as `…`, and no note
-- sends the reader to rewrite a test that is only left inside that proof.
type Span = { low: Nat, high: Nat, ok: low ≤ high }

def Span.read (low high: Nat): Option Span := if ok: low ≤ high then Some { low, high, ok } else None

theorem swapped ∀ (low high: Nat)
    (ok: low ≤ high)
    (other: high ≤ high):
    Span.read low high = Some { low = high, high, ok = other } :=
  cases
