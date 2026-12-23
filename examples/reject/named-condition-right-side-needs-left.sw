-- expect-error: E-AUTO-STUCK
-- In a named condition each side of `&&` is a proposition on its own, so
-- the right side's index isn't known to be in range. The message says that
-- the left side would settle it, and what to write: the condition without
-- its name, or two nested `if`s (SW-7700).
import Std (List, Nat)

def named (xs: List Nat) (i x: Nat): Nat := if h: i < xs.length && xs.getLt i == x then 1 else 0
