-- expect-error: E-ABILITY
-- Beside `match-of-functions-wrong-arm.sw`: here the arm that performs `Fail`
-- may not either, and both are told (SW-9171).
import Std (Fail, List, Nat)

def small (n: Nat): {Fail} Nat := if n > 9 then Fail.fail "big" else n

def eachSmall (strict: Bool) (xs: List Nat): List Nat :=
  xs.map (match strict with
    | True => (k => small k)
    | False => (k => "no"))
