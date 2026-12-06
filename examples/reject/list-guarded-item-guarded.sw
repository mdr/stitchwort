-- expect-error: E-PARSE
-- A guarded item's item is an element or a spread, not another guarded item:
-- `if d => x` there would read as a lambda, so the error says to join the
-- conditions.
import Std (List, Nat)

def some (c d: Bool) (x: Nat): List Nat := [0, if c => if d => x]
