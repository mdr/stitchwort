-- A `decreasing` definition's call stays folded, and a native number
-- operation reads it as the number it computes to (SW-5987). Left to
-- `Nat.mul`'s case tree, `n * big 3` would add `big 3` to itself `n` times,
-- one call deep each, and run out of depth for a large `n`.

import Std (Nat)

def big (n: Nat): Nat
    decreasing n
:=
  if 0 < n then big (n / 2) else 1000000000000

def square (r: Nat): Nat := r * r

theorem bigOnTheRight: Nat.equal (1000000000000 * big 3) 1000000000000000000000000 = True := byComputing
theorem bigTwice: Nat.equal (big 3 * big 3) 1000000000000000000000000 = True := byComputing
theorem bigSquared: Nat.equal (square (big 3)) 1000000000000000000000000 = True := byComputing
theorem bigUnderLeq: Nat.leq 5 (big 3 - 1000000000000 + 5) = True := byComputing

test "square of a decreasing call" := square (big 3) == 1000000000000000000000000
