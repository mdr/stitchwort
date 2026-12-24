-- expect-error: E-TYPE-MISMATCH
-- A lambda as a constructor's argument where nothing has said the type yet:
-- there is no expected type to take `x`'s from, and only a function's
-- argument (SW-7992) and a list's item (SW-8115) are inferred from what
-- comes later. The message names the parameter to annotate, not the
-- unknown.

import Std (Nat, Option)

def count: Nat :=
  let step := Some (x => x + 1)
  1
