-- expect-error: E-AUTO-STUCK
-- The later test doesn't bound `b` (`b > xs.length` leaves `b = xs.length`
-- possible), so the read is still refused, with the bound it needs.
import Std (List, Nat)

def stillRefused (xs: List Nat) (a b x: Nat): Nat :=
  if a >= xs.length then 0
  else if xs.getLt a == x then 0
  else if b > xs.length || x == 3 then 0
  else xs.getLt b
