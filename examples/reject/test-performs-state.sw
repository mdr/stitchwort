-- expect-error: E-ABILITY
-- A test may perform `Fail` and `Abort` (D4044, D4045), and no other
-- ability: `State` needs a starting state only a handler can give. A test
-- has no type to add it to, so the error says to handle it (SW-6586).
import Std (State)

def tick (): {State Nat} Nat :=
  State.modify (n => n + 1)
  State.get ()

test "ticks" := tick () == 1
