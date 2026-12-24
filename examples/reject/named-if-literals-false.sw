-- expect-error: E-AUTO-FALSE
-- With its literals settled, `h: 1200 ≤ 300000` tells `within` its `most`,
-- and the `[auto]` proof it then asks for is of something false (SW-7790).
import Std (Nat)

def within [most: Nat] (n: Nat) (bounded: n ≤ most) [auto small: most ≤ 100000]: Nat := most - n

def tooFar: Nat := if h: 1200 ≤ 300000 then within 1200 h else 0
