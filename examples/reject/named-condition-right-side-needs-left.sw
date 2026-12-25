-- expect-error: E-AUTO-STUCK
-- In a named condition each side of `&&` is a proposition on its own, so
-- the right side's index isn't known to be in range. The message says that
-- the left side would settle it, and what to write: the condition without
-- its name, or two nested `if`s (SW-7700). A membership and a conjunction
-- on the left would be known without the name as well (SW-8355, SW-8361).
import Std (Bool, List, Nat)

def named (xs: List Nat) (i x: Nat): Nat := if h: i < xs.length && xs.getLt i == x then 1 else 0

def listed (n: Nat) (xs: List Nat) [auto h: n ∈ xs]: Bool := n != 0

def unlisted (n: Nat) (xs: List Nat) [auto h: n ∉ xs]: Bool := n != 0

def member (n: Nat) (xs: List Nat): Nat := if h: n ∈ xs && listed n xs then 1 else 0

def notMember (n: Nat) (xs: List Nat): Nat := if h: n ∉ xs && unlisted n xs then 1 else 0

def both (xs: List Nat) (i x: Nat) (flag: Bool): Nat :=
  if h: (i < xs.length && flag) && xs.getLt i == x then 1 else 0
