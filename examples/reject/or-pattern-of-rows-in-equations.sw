-- expect-error: E-ARITY
-- As or-pattern-of-rows.sw, for a definition's own arms: whichever arm has the
-- rows, the first or a later one.
import Std (List, Nat)

def first: List Nat → List Nat → Nat
  | [], _ | _, [] => 0
  | [x, .._], [y, .._] => x + y

def later: List Nat → List Nat → Nat
  | [x, .._], [y, .._] => x + y
  | [], _ | _, [] => 0
