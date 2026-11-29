-- expect-error: E-PARSE

import Std (List, Nat)

-- The result comes after `=>`.
def copy (xs: List Nat): List Nat := [for x in xs]
