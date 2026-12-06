-- expect-error: E-VEC-LITERAL
-- Only a `Vec` spreads into a `Vec` literal; a list's length isn't in its type.
import Std (List, Vec)

def withList (xs: List Nat): Vec Nat 3 := [0, ..xs]
