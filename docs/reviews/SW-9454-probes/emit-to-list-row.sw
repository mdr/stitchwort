-- `count` has `Ask`, and still: "`Ask` isn't in the abilities of the enclosing function or handler".
-- `Emit.toList` is for `Emit` alone, and `Emit.toListIn` lets other abilities through; the message doesn't say so.
-- `State.run` and `Fail.toResult` let them through under their plain names.
import Std (Emit, Nat, State)

ability Ask where
  ask: Nat → {Ask} Nat

def noisy (): {Ask, Emit Nat} () := Emit.emit (ask 1)

def count (): {Ask} Nat := (Emit.toList (() => noisy ())).fst.length

-- The same words for a function that must be pure: `State.modify` takes `s → s`. `let k := ask 1` first is right.
def added (): {Ask, State Nat} () := State.modify (+ ask 1)
