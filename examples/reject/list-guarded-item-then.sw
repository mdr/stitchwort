-- expect-error: E-PARSE
-- An item there only when a condition holds is written `if c => x`; `if c
-- then x` is an expression and needs its `else`.
import Std (List, Nat)

def items (c: Bool): List Nat := [1, if c then 2, 3]
