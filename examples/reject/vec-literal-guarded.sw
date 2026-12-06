-- expect-error: E-VEC-LITERAL
-- A guarded item makes a `Vec` literal's length depend on a value, so it is
-- refused.
import Std (Vec)

def maybe (c: Bool): Vec Nat 1 := [if c => 1]
