-- expect-error: E-VEC-LENGTH
-- A `Vec` literal's number of items is its length, which must be the
-- expected one.
import Std (Vec)

def four: Vec Nat 4 := [1, 2, 3]
