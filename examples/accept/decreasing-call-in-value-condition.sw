-- A recursive call in an `if`'s condition, inside an `if` of its own, where
-- neither branch of the outer `if` calls the definition. The condition is
-- written twice in the elaborated `if` (the proposition and its `Decidable`
-- instance), and both copies are rewritten together, named or not (SW-2230).
-- With a call in a branch as well, it is still refused
-- (`reject/decreasing-call-in-condition.sw`).

import Std (Nat)

-- How many of the steps from `i` to `n` see a small value two steps on.
def smallAhead (n i: Nat): Nat
    decreasing n - i
:=
  if h: i + 1 ≤ n then
    (if big: (if i + 2 ≤ n then smallAhead n (i + 2) else 0) < 2 then 1 else 0) + smallAhead n (i + 1)
  else 0

-- The same with the inner condition unnamed.
def smallAheadUnnamed (n i: Nat): Nat
    decreasing n - i
:=
  if h: i + 1 ≤ n then
    (if (if i + 2 ≤ n then smallAheadUnnamed n (i + 2) else 0) < 2 then 1 else 0) + smallAheadUnnamed n (i + 1)
  else 0

test "smallAhead" :=
  smallAhead (n := 0) (i := 0) == 0 ∧ smallAhead (n := 3) (i := 0) == 3 ∧ smallAheadUnnamed (n := 3) (i := 0) == 3
