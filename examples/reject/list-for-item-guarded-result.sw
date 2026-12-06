-- expect-error: E-PARSE
-- A `for` item's result is an element or a spread, not a guarded item: its
-- condition goes among the qualifiers, `for x in xs, if x > 1 => x`.
import Std (List, Nat)

def big (xs: List Nat): List Nat := [0, for x in xs => if x > 1 => x]
