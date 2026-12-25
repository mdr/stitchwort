-- expect-error: E-AUTO-STUCK
-- Leaving out the name of a condition helps where the left side is read as a
-- proposition without it too. A `Bool` such as `i == 3` tells the right side
-- nothing there either, so the message says to test one side at a time
-- (SW-8362).
import Std (Bool, List, Nat)

def equal (xs: List Nat) (i: Nat) (h: xs.length = 7): Nat :=
  if k: i == 3 && xs.getLt i == 1 then 1 else 0

def negated (xs: List Nat) (i: Nat): Nat := if h: !(i < xs.length) || xs.getLt i == 1 then 1 else 0

def member (xs: List Nat) (i: Nat) (h: xs = [0, 1]) (k: xs.length = 2): Nat :=
  if j: i ∈ [0, 1] && xs.getLt i == 1 then 1 else 0

def three (xs: List Nat) (i: Nat) (h: xs.length = 7): Nat :=
  if k: i == 3 && xs.length = 7 && xs.getLt i == 1 then 1 else 0
