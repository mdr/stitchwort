namespace Probe.Knot
import Probe.St (State)

-- A state holding a computation that itself uses a state.
def knot(): {State (() → {State Nat} Nat)} Nat :=
  let f := State.get()
  f()
