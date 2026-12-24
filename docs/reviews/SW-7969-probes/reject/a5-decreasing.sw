-- expect-error: E-TYPE-MISMATCH
-- (a) A `decreasing` function with a default, not retyped: its own call that leaves the default out. Refused before and after (finding 1); with `(start := start)` it checks.
import Std (Fail, Nat)

def plain (n: Nat) (f: () → {Fail | e} Nat) (start: Nat := 2): {Fail | e} Nat
    decreasing n
:=
  if h: n == 0 then f () + start else plain (n - 1) f + 1

def outside: {Fail} Nat := plain 3 (() => 7)
