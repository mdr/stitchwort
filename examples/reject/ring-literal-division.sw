-- expect-error: E-TYPE-MISMATCH
-- A ring's numerals bring no division: `/` is on `Nat`, `Int`, `Float` and
-- `Rat` only, so at `Mod 7` it is refused (D4002).
import Std (Mod)

def half (x: Mod 7): Mod 7 := x / 2
