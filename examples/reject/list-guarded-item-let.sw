-- expect-error: E-PARSE
-- A guarded item starts with `if`: a comprehension's `let` can't start one.
import Std (List, Nat)

def items (n: Nat): List Nat := [1, let m := n * 2, if m > 3 => m]
