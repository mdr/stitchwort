-- expect-error: E-UNKNOWN-FIELD
-- Pairs with accept/dot-call-waits-for-row.sw: what is mapped performs, so
-- `v.map say` is a computation, in a function that may perform nothing.
import Std (List, Nat, State, IO)

def say (n: Nat): {IO} Nat :=
  IO.print "x"
  n

def next (): {State (List Nat), IO} List Nat := State.gets (v => (v.map say).reverse)
