-- SW-7244 probe: CollatzPartial.sw with fuel (100,000, never reached) in
-- place of `{Partial}`: the ceiling for compiling partial recursion as
-- ordinary recursion (docs/proposals/partial-as-recursion.md §1).
--
--   $ stitchwort run --native CollatzFuel.sw
import Std (Nat, IO)

def next (n: Nat): Nat := if n % 2 == 0 then n / 2 else 3 * n + 1

def collatzSteps (fuel n: Nat): Nat := match fuel, n with
  | 0, _ => 0
  | _, 1 => 0
  | Succ more, n => 1 + collatzSteps more (next n)

def total (n sum: Nat): Nat := match n with
  | 0 => sum
  | Succ k => total k (sum + collatzSteps 100000 n)

def main(): {IO} () := IO.print (Nat.toText (total 300000 0))
