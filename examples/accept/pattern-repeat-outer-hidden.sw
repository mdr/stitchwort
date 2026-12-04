-- expect-warning: L-SHADOW
-- A repeat compares only names bound within one arm's patterns (D3947): a
-- name from outside the arm, here the header's `x`, is hidden by the arm's
-- `x`, as before, which the hint `L-SHADOW` points out. So `x` in the body is
-- the list's first element, not the parameter.
import Std (List, Nat)

def headPlusLength (x: Nat): List Nat → Nat
  | [x, ..rest] => x + rest.length
  | [] => x

test "the arm's x is the head" := headPlusLength 100 [1, 2, 3] == 3
