-- expect-error: E-CANNOT-INFER
-- A lambda as an item of a list whose type nothing says, before it or
-- after (SW-8115): `x`'s type is never known, so it must be written.

import Std (List, Nat)

def count: Nat :=
  let steps := [x => x]
  steps.length
