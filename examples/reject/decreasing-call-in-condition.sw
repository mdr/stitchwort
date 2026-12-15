-- expect-error: E-DECREASING
-- A recursive call in an `if`'s condition isn't supported yet when a branch
-- of that `if` calls the definition too, even where an `if` around the call
-- would give it its fact (SW-2145, F1). A call in a condition whose branches
-- don't call it is supported (`accept/decreasing-call-in-value-condition.sw`).
import Std (Nat)

def climbBoth (n: Nat) (i: Nat): Nat
    decreasing n - i
:=
  if (if i + 2 ≤ n then climbBoth n (i + 2) else 0) + i < n
  then climbBoth n (i + 1)
  else 0
