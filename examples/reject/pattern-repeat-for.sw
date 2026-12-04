-- expect-error: E-PATTERN-REPEAT
-- A generator without `some` keeps every element, so a name written twice in
-- its pattern can't compare the parts; a condition after it can.
import Std (List, Nat)

def doubles (pairs: List (Nat, Nat)): List Nat := [for (a, a) in pairs => a]
