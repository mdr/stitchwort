-- expect-error: E-VEC-LENGTH
-- With a final spread, the items before it can't outnumber the expected
-- length: `[1, 2, ..v]` has at least 2.
import Std (Vec)

def tooMany (v: Vec Nat 0): Vec Nat 1 := [1, 2, ..v]
