-- expect-error: E-INSTANCE-NONE
-- A proof field is left out of a derived `==` whatever it proves (D4187),
-- except one whose type mentions an earlier proof field: `q` is about `p`.
-- That isn't derived yet, and the note says so.

import Std (Nat)

type Twice = { n: Nat, p: 1 ≤ n, q: p = p }

def same (a b: Twice): Bool := a == b
