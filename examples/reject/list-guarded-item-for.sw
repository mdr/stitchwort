-- expect-error: E-PARSE
-- A guarded item's item is an element or a spread, not a `for`: the condition
-- goes among the qualifiers, or the comprehension is spread.
import Std (List, Nat)

def some (c: Bool) (xs: List Nat): List Nat := [0, if c => for x in xs => x]
