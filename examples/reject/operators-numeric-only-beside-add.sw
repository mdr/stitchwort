-- expect-error: E-TYPE-MISMATCH
-- `/` keeps a group to the number types, so on `Mod 7` the error names `/`,
-- the operator the type is refused for, not the `+` it is part of.
import Std (Mod)

def adjust (x: Mod 7): Mod 7 := x / 2 + -1
