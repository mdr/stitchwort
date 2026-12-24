-- expect-error: E-AUTO-STUCK
-- A named condition of three sides whose last needs the first, or the two
-- before it together: the message says so, and its advice doesn't print a
-- condition with a side left out (SW-7762).
namespace NamedConditionEarlierSide

import Std (List, Nat)

def firstNeeded (xs: List Nat) (i x: Nat): Nat := if h: i < xs.length && x < 3 && xs.getLt i == x then 1 else 0

def bothNeeded (xs: List Nat) (i j x: Nat): Nat := if h: i < xs.length && j < i && xs.getLt j == x then 1 else 0

def afterAnother (xs: List Nat) (i x: Nat): Nat := if h: x < 3 || i >= xs.length || xs.getLt i == x then 1 else 0
