-- expect-error: E-FOR-REFUTABLE

import Std (List, Nat, Option)

-- A generator's pattern must match every element; `some` keeps only the
-- ones it matches.
def present (items: List (Option Nat)): List Nat := [for Some x in items => x]
