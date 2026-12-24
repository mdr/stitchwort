-- expect-warning: L-REWRITE-UNUSED
-- A rule whose own proof has a `rewrite` that would take an `if` to its
-- branch is skipped the first time the list runs, as it always was, and `g`
-- closes the goal: the proof and its warning stay as they were. Only a list
-- that fails without such a rule is run again with it
-- (rewrite-repeatedly-rule-rewrites-if.sw). With the rule applied first,
-- `f n` would become `f (n + 1)`, which `g` doesn't rewrite.
import Std (Nat)

type Span = { low: Nat, high: Nat, ok: low ≤ high }

def Span.read (low high: Nat): Option Span := if ok: low ≤ high then Some { low, high, ok } else None

theorem skipped ∀ (low high n: Nat)
    (ok: low ≤ high) (f: Nat → Nat)
    (e: Span.read low high = Some { low, high, ok } → f n = f (n + 1))
    (g: f n = 0):
    f n = 0 :=
  rewrite repeatedly [e (rewrite ok), g]
