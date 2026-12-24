-- An `if` inside the branch of another on the same test: one `rewrite` with
-- the test's proof takes both to their branches, as one `match` or `cases`
-- does. Writing the rule once for each still checks.
import Std (Nat)

type Span = { low: Nat, high: Nat, ok: low ≤ high }

def nest (low high: Nat): Option Span :=
  if ok: low ≤ high then (if again: low ≤ high then Some { low, high, ok = again } else None) else None

theorem once ∀ (low high: Nat) (ok: low ≤ high): nest low high = Some { low, high, ok } := rewrite ok

theorem onceThen ∀ (low high: Nat) (ok: low ≤ high): nest low high = Some { low, high, ok } :=
  rewrite ok then (byComputing: (Some { low, high, ok }: Option Span) = Some { low, high, ok })

theorem twice ∀ (low high: Nat) (ok: low ≤ high): nest low high = Some { low, high, ok } := rewrite ok, ok

theorem byMatch ∀ (low high: Nat) (ok: low ≤ high): nest low high = Some { low, high, ok } := match e: low ≤ high with
  | True => byComputing

theorem byCases ∀ (low high: Nat) (ok: low ≤ high): nest low high = Some { low, high, ok } := cases
