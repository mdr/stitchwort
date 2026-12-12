-- A `decreasing` definition passed, as itself, to a local definition that
-- takes two functions: first as one, then as the other. The lemmas
-- `decreasing` generates (that the local definition gives the same result
-- for two recursive calls that agree) differ by which parameter the
-- recursive call is, so each call gets its own.

import Std (Nat)

def countDown (n: Nat): Nat
    decreasing n
:=
  def both (first second: (k: Nat) → [auto lt: k < n] → Nat) (m: Nat): Nat :=
    if below: m - 1 < n then first (m - 1) + second (m - 1) else 0
  def constant (k: Nat) [auto lt: k < n]: Nat := k
  if n == 0 then 0 else both countDown constant n + both constant countDown n

test "countDown" := countDown 2 == 2
