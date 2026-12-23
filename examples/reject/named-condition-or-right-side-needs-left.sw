-- expect-error: E-AUTO-STUCK
-- In a named condition each side of `||` is a proposition on its own, so
-- the right side doesn't know that the left is false. The message says so,
-- and what to write: the condition without its name, or one test after the
-- other (SW-7700).
import Std (List, Nat)

def namedOr (xs: List Nat) (i x: Nat): Nat := if h: i >= xs.length || xs.getLt i == x then 1 else 0
