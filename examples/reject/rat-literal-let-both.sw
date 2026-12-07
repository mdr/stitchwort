-- expect-error: E-TYPE-MISMATCH
-- A decimal in a `let` takes the type of its first use that says one, as a
-- numeral does: here `r + h` makes `h` a `Rat`, so `x + h` mixes a `Float`
-- with a `Rat` (docs/proposals/rat-default-decimals.md §6).
import Std (Rat, Float)

def both (r: Rat) (x: Float): Bool :=
  let h := 0.5
  r + h == r && x + h == x
