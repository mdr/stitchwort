-- expect-error: E-INSTANCE-NONE
-- `=` compares plain values, but `step n` is a computation: it performs
-- `Fail`. The `=` is pointed at, and the note says to bind the computation
-- first.

import Std (Fail, Nat)

def step (n: Nat): {Fail} Nat := if n = 0 then Fail.fail "zero" else n - 1

def compare (n: Nat): {Fail} Bool := step n = 1
