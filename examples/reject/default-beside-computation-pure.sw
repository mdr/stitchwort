-- expect-error: E-ABILITY
-- The argument goes to `n`, so it is run first, which a function that performs
-- nothing can't do (SW-8483).
import Std (Effect, Fail, Nat)

def Thunk: Type := Effect.Comp Effect.NoOp Effect.NoRes Nat

def next (n: Nat): Thunk := n + 1
def positive (n: Nat): {Fail} Nat := if n == 0 then Fail.fail "zero" else n

def number (first: Thunk := next 1) (n: Nat): Nat := n * 2

def quiet (n: Nat): Nat := number (positive n)
