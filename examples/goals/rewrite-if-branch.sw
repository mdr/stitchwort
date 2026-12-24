-- The goal after a step takes an `if` to its branch shows the branch, not
-- the `if` with a test that is already `True`. Where the branch uses the
-- proof of its test, the proof it is given is the compiler's own, shown as
-- `…`: any two proofs of a proposition are equal.
import Std (Nat)

type Span = { low: Nat, high: Nat, ok: low ≤ high }

def Span.read (low high: Nat): Option Span := if ok: low ≤ high then Some { low, high, ok } else None

def side (low high: Nat): Nat := if low ≤ high then 1 else 2

theorem plain ∀ (low high: Nat) (ok: low ≤ high): side low high = 3 := rewrite ok then ?

theorem kept ∀ (low high: Nat) (ok: low ≤ high): Span.read low high = None := rewrite ok then ?

theorem other ∀ (low high: Nat)
    (over: (low <= high) = False):
    Span.read low high = Some { low = 0, high = 0, ok = byComputing } :=
  rewrite over then ?

theorem split ∀ (low high: Nat): Span.read low high = None := match e: low ≤ high with
  | True => ?
  | False => ?

theorem inHypothesis ∀ (low high: Nat) (ok: low ≤ high) (none: Span.read low high = None): Void :=
  rewrite ok at none then ?
