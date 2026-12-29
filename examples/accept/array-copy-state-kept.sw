-- expect-warning: W-ARRAY-COPY
-- A state read with `State.get` and still used after a `State.modify` that
-- changes it: the change copies, since both versions are held
-- (docs/codes/W-ARRAY-COPY.md).
import Std (Array, Nat, State)

def markAndBefore (i: Nat): {State (Array Nat)} Array Nat :=
  let before := State.get()
  State.modify (cells => cells.set i 1)
  before

-- The function's own parameter used again: a copy whoever calls it.
def markIfLong (i: Nat): {State (Array Nat)} () := State.modify (cells =>
  let marked := cells.set i 1
  if cells.size > 10 then marked else marked.push 0)
