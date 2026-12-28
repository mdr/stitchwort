-- expect-error: E-ABILITY
-- A `let` runs the call it is given, so a handler further down doesn't handle
-- what the call performs, whichever ability that is.
import Std (State)

def next (): {State Nat} Nat :=
  let n := State.get ()
  State.put (n + 1)
  n

def inHandler: Nat := State.eval 0 (() => next ())

def later: Nat :=
  let n := next ()
  State.eval 0 (() => n)
