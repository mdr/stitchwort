-- expect-error: E-PARSE

import Std (List, Nat)

-- A comprehension starts with a generator: the guard has nothing to test.
def evens (xs: List Nat): List Nat := [for if True, x in xs => x]
