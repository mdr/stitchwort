-- expect-error: E-PARSE
-- `∖` isn't an operator, so it is refused with a note on what to write
-- instead (D1208): the function, `Set.difference`.
import Std (Set)

def without (a b: Set Nat): Set Nat := a ∖ b
