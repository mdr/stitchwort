-- expect-error: E-PATTERN-REPEAT
-- A lambda's pattern parameter can't fail, so a name written twice in it
-- can't compare the parts.
import Std (List, Nat)

def firsts (pairs: List (Nat, Nat)): List Nat := pairs.map (((a, a)) => a)
