-- expect-error: E-PATTERN-REPEAT
-- A lambda's parameters, names and patterns together, bind each name once:
-- `a a => a` would hide the first `a`, as `def two (x: Nat) (x: Nat)` would
-- (`E-DUPLICATE-PARAMETER`).
import Std (Nat)

def second: Nat → Nat → Nat := a a => a
