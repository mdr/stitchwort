-- expect-error: E-ABILITY
-- A dot call on a call of a parameter (`(keys x).map halve`) is found to
-- call `List.map` before its receiver is checked, so in a pure context a
-- callback that fails is the ability it performs, named at the call, not
-- a list type that doesn't match (SW-5146, SW-5169).
import Std (Fail, List, Nat)

def halve (n: Nat): {Fail} Nat := if n % 2 == 0 then n / 2 else Fail.fail "odd"

def halveKeys (keys: Nat → List Nat) (x: Nat): List Nat := (keys x).map halve
