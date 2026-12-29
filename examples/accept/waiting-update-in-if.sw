-- A record update that waits for its type in a branch of an `if` has the test's
-- fact once it is made (SW-7984).
import Std (List, Nat, State)

type Position = { n: Nat, positive: 0 < n }

def byArithmetic (ns: List Nat): {State Position} List () := ns.map (k =>
  let position := State.get ()
  if k == 0 then () else State.put { position | n = k, positive = arithmetic })

def leftOut (ns: List Nat): {State Position} List () := ns.map (k =>
  let position := State.get ()
  if k > 9 then ()
  else if k == 0 then ()
  else State.put { position | n = k })

test "the last that isn't 0" :=
  ((State.run { n = 1 } (() => byArithmetic [3, 0])).fst.n, (State.run { n = 1 } (() => leftOut [4, 0, 12])).fst.n)
    == (3, 4)
