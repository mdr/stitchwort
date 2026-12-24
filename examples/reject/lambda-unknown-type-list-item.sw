-- expect-error: E-TYPE-MISMATCH
-- A lambda as an item of a list whose type nothing has said yet: there is
-- no expected type to take `x`'s from, and only a function's argument is
-- inferred from what comes later (SW-7992). The message names the
-- parameter to annotate, not the unknown.

import Std (List, Nat)

def count: Nat :=
  let steps := [x => x + 1]
  steps.length
