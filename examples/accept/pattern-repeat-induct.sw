-- A recursive function with a repeat, and a proof by `match induct`: the
-- repeat's case takes a binder for each occurrence and then the equation,
-- as a guard's does (docs/proposals/equality-patterns.md §4.5). In goals
-- the second `a` is shown `a✝`.
import Std (Bool, List, Nat)

-- How many equal neighbours, taken two at a time.
def pairs: List Nat → Nat
  | [a, a, ..rest] => 1 + pairs rest
  | [_, ..rest] => pairs rest
  | [] => 0

test "counts equal pairs" := pairs [1, 1, 2, 3, 3, 3] == 2

test "none" := pairs [1, 2, 3] == 0

theorem pairsLe ∀ (xs: List Nat): pairs xs ≤ xs.length := match induct (pairs xs) with
  | eq1 a again rest same below => arithmetic
  | eq2 x rest notArm1 below => arithmetic
  | eq3 => byComputing
