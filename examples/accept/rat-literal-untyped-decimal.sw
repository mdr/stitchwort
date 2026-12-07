-- A decimal with no type waits for the rest of the declaration, as a
-- numeral does, so a later line that uses it with a `Rat` makes it one
-- (docs/proposals/rat-default-decimals.md §4.1).
import Std (Rat)

def addHalf (r: Rat): Rat :=
  let h := 0.5
  r + h

test "h is a Rat" := addHalf 1 == 1.5
