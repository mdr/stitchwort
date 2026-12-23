-- expect-error: E-AUTO-STUCK
-- The `then` branch of `if h: a || b` knows only that one of them holds, so
-- the index isn't known to be in range there; the `else` branch knows that
-- neither does (`examples/accept/or-else-branch-knows-neither.sw`).
namespace OrThenBranch

import Std (List, Nat)

def named (xs: List Nat) (i x: Nat): Nat := if h: i < xs.length || x == 3 then xs.getLt i else 0
