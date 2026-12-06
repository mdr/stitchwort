-- expect-error: E-VEC-LITERAL
-- A spread in a `Vec` literal can only come last, for now.
import Std (Vec)

def around (v: Vec Nat n): Vec Nat (Succ n) := [..v, 0]
