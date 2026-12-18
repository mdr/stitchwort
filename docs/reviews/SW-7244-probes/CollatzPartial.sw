-- SW-7244 probe: examples/accept/collatz.sw's `collatzSteps`, unchanged, summed
-- over 1..300,000 (35.7 million partial calls). Its fuel twin is
-- CollatzFuel.sw; see docs/proposals/partial-as-recursion.md §1.
--
--   $ stitchwort run --native CollatzPartial.sw
import Std (Nat, IO)

def next (n: Nat): Nat := if n % 2 == 0 then n / 2 else 3 * n + 1

def collatzSteps: Nat → {Partial} Nat
  | 1 => 0
  | n => 1 + collatzSteps (next n)

def total (n sum: Nat): {Partial} Nat := match n with
  | 0 => sum
  | Succ k => total k (sum + collatzSteps n)

def main(): {IO, Partial} () := IO.print (Nat.toText (total 300000 0))
