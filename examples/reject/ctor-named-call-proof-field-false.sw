-- expect-error: E-AUTO-FALSE
-- A named-argument call that leaves out a proof field finds it as a named
-- construction does: decided false, it is `E-AUTO-FALSE` naming the field.

type Shape = | Square (side: Nat) (positive: side ≠ 0) | Dot

def flat: Shape := Square (side := 0)
