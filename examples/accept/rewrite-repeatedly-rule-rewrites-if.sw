-- A rule of `rewrite repeatedly` whose own proof has a `rewrite` that takes
-- an `if` to its branch: that inner `rewrite` is no rule of the list, so it
-- has every way a `rewrite` has, as it does when the rule is named in a
-- `let` first.
import Std (Nat)

type Span = { low: Nat, high: Nat, ok: low ≤ high }

def Span.read (low high: Nat): Option Span := if ok: low ≤ high then Some { low, high, ok } else None

theorem inTheList ∀ (low high n: Nat)
    (ok: low ≤ high) (f: Nat → Nat)
    (e: Span.read low high = Some { low, high, ok } → f n = 0):
    f n = 0 :=
  rewrite repeatedly [e (rewrite ok)]

theorem namedFirst ∀ (low high n: Nat)
    (ok: low ≤ high) (f: Nat → Nat)
    (e: Span.read low high = Some { low, high, ok } → f n = 0):
    f n = 0 :=
  let h := e (rewrite ok)
  rewrite repeatedly [h]
