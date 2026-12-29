-- A lambda with no type written may come first in a list whose other
-- functions perform something: the list has the abilities of all of them.
import Std (Fail, List, Nat)

def risky (n: Nat): {Fail} Nat := if n = 0 then Fail.fail "zero" else n

def lambdaFirst (n: Nat): {Fail} List Nat := [x => x, risky].map (f => f n)

def lambdaLast (n: Nat): {Fail} List Nat := [risky, x => x].map (f => f n)

test "whichever comes first" :=
  Fail.toOption (() => lambdaFirst 3) = Some [3, 3] ∧ Fail.toOption (() => lambdaLast 3) = Some [3, 3]
