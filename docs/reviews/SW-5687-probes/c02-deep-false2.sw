import Std (Eq, Nat)
def count: Nat → Nat
  | Zero => Zero
  | Succ n => Succ (count n)
def flip: Bool → Bool
  | True => False
  | False => True
def parity: Nat → Bool
  | Zero => True
  | Succ n => flip (parity n)
-- false at the very end of a deep computation, both sides deep
theorem bad1: count 2000000 = count 2000001 := byComputing
theorem bad2: count 2500000 = 2499999 := byComputing
theorem bad3: (count 2000000 == 2000001) = True := byComputing
theorem bad4: parity (count 2000001) = True := byComputing
