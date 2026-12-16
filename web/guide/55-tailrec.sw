-- `@[tailrec]` asks the compiler to check that every recursive call is the
-- last thing the function does, so it runs as a loop with no frame per call
-- (in JavaScript, a `for (;;)`). Here the total is carried down in
-- `total`. Writing `x + sumFrom rest` instead is a compile error:
-- "its result is an operand of `+`, which runs after it returns".
import Std (List, Nat)

@[tailrec]
def sumFrom (total: Nat): List Nat → Nat
  | [] => total
  | [x, ..rest] => sumFrom (total + x) rest

test "sum a long list" := sumFrom 0 (0 ..< 100000) == 4999950000
