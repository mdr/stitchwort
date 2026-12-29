-- A proof field that a record update makes stale, and doesn't give, is looked for
-- as one left out of a literal is (SW-8224).
import Std (Fail, Nat)

type Low = { n: Nat, top: Nat, ok: n < top }

def fromHypothesis (low: Low) (k: Nat) (h: k < low.top): Low := { low | n = k }

def fromIf (low: Low) (k: Nat): Low := if k < low.top then { low | n = k } else low

def fromTest (low: Low) (k: Nat): Low := if k == 0 || k ≥ low.top then low else { low | n = k }

def byRunning (low: Low): Low := { low | n = 2, top = 5 }

def fromEnsure (low: Low) (k: Nat): {Fail} Low :=
  Fail.ensure (k < low.top) "too large"
  { low | n = k }

theorem keepsTop ∀ (low: Low) (k: Nat) (h: k < low.top): (fromHypothesis low k h).top = low.top := byComputing

def four: Low := { n = 1, top = 4 }

test "updated" := ((fromIf four 3).n, (fromIf four 4).n, (fromTest four 2).n, (byRunning four).top) == (3, 1, 2, 5)
