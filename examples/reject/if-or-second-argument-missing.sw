-- expect-error: E-AUTO-STUCK
-- Two `[auto]` arguments of one call: the test proves the first, so the error
-- names the second.
import Std (Nat)

def two (a b: Nat) [auto small: a <= 5] [auto alsoSmall: b <= 5]: Nat := a + b

def secondMissing (a b x: Nat): Nat := if a > 5 || x == 3 then 0 else two a b
