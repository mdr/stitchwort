-- expect-error: E-TYPE-MISMATCH
-- One arm of a `match` that gives functions is wrong. The other, which may
-- perform `Fail` here, isn't said to be (SW-9171).
import Std (Fail, List, Nat)

def small (n: Nat): {Fail} Nat := if n > 9 then Fail.fail "big" else n

def eachSmall (strict: Bool) (xs: List Nat): {Fail} List Nat :=
  xs.map (match strict with
    | True => (k => small k)
    | False => (k => "no"))

def eachSmallLast (strict: Bool) (xs: List Nat): {Fail} List Nat :=
  xs.map (match strict with
    | True => (k => "no")
    | False => (k => small k))
