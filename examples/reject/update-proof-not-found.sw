-- expect-error: E-RECORD-UPDATE
-- The new `n` needs a new `ok`, and nothing here says that `k < low.top`
-- (SW-8224).
import Std (Nat)

type Low = { n: Nat, top: Nat, ok: n < top }

def update (low: Low) (k: Nat) (h: k ≤ low.top): Low := { low | n = k }
