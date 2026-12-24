-- expect-error: E-CANNOT-INFER
-- A lambda passed where nothing says what is expected, and nothing after
-- it says either (SW-7992): `x`'s type is never known, so it must be
-- written.

import Std (Nat)

type Builder (f: Type) = { made: f, count: Nat }

def Builder.of (make: f): Builder f := { made = make, count = 0 }

def count: Nat :=
  let builder := Builder.of (x => x)
  builder.count
