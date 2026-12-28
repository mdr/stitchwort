-- expect-error: E-CANNOT-INFER
-- A lambda as a constructor's argument where nothing has said the type yet is
-- inferred, as a function's argument is (SW-7688,
-- `examples/accept/lambda-unknown-type-inside.sw`). Nothing here ever says
-- what `x` is, and the message names it.

import Std (Nat, Option)

def count: Nat :=
  let step := Some (x => x)
  1
