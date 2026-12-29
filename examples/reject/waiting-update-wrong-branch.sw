-- expect-error: E-ARITHMETIC
-- The update is in the branch where `k` is 0 (SW-7984).
import Std (List, Nat, State)

type Position = { n: Nat, positive: 0 < n }

def wrong (ns: List Nat): {State Position} List () := ns.map (k =>
  let position := State.get ()
  if k == 0 then State.put { position | n = k, positive = arithmetic } else ())
