-- expect-error: E-AUTO-STUCK
-- A `?` under an `if` on a `Bool` test gives its goal, and the error beside
-- it, a call nothing bounds, is reported as itself.
import Std (List, Nat)

def small (n: Nat) [auto ok: n ≤ 5]: Nat := n

def open (xs: List Nat) (a x: Nat): Nat := if a >= xs.length || x == 3 then 0 else xs.getLt a [ok := ?]

def refused (a: Nat): Nat := small a
