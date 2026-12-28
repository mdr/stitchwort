-- A test that may fail is checked as a `Bool` first, and as one that may fail
-- only if the error is about an ability. Here that error is of a lambda that
-- the check with computed calls run gets past, to an error of another kind. It
-- decides all the same, though it isn't one to tell (SW-8929, SW-8924).
import Std (Nat, Bool, Result, Fail)

def nonzero (n: Nat): {Fail} Nat := if n == 0 then Fail.fail "zero" else n

def notOne (n: Nat): {Fail} Nat := if n == 1 then Fail.fail "one" else n

def into (x: a) (f: a → b): b := f x

def orZero (f: () → {Fail} Nat): Nat := match Fail.toResult f with
  | Ok n => n
  | Err _ => 0

test "in a list" :=
  orZero (() => into ((if True then nonzero else notOne) 5) (v => v.max 2)) == 5
    && [(if True then nonzero else notOne) 3] == [3]

test "in an Option" :=
  orZero (() => into ((if True then nonzero else notOne) 5) (v => v.max 2)) == 5
    && Some ((if True then nonzero else notOne) 3) == Some 3
