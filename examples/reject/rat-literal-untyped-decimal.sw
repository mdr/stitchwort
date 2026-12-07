-- expect-error: E-TYPE-MISMATCH
-- A decimal with no type is a `Float`, also when a later line uses it
-- with a `Rat` (D4001): annotate it, `let h: Rat := 0.5`.
import Std (Rat)

def addHalf (r: Rat): Rat :=
  let h := 0.5
  r + h
