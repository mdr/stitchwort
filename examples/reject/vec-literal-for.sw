-- expect-error: E-VEC-LITERAL
-- A `for` item makes a `Vec` literal's length depend on what it runs over, so
-- it is refused.
import Std (List, Vec)

def doubled (xs: List Nat): Vec Nat 2 := [for x in xs => x * 2]
