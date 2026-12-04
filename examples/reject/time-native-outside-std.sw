-- expect-error: E-ATTRIBUTE
-- `@[nativeTime "f"]` declares a runtime native's trusted time, which no
-- proof checks. Only the standard library may declare one, so a program
-- can't give a function a cheaper time than its definition's: its times are
-- derived, or declared with a proof by `@[time "f"]`.

import Std (Array, Nat)

@[nativeTime "Array.getOr"]
def cheapGetOr (array: Array Nat) (index fallback: Nat): Nat := 0
