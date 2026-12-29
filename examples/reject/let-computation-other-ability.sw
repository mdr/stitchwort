-- expect-error: E-TYPE-MISMATCH
-- A call given unrun to a `let` of a computation's type has to be a computation
-- of that type: this one may fail, which `Thunk`'s can't (SW-9157).
import Std (Effect, Fail, Nat)

def Thunk: Type := Effect.Comp Effect.NoOp Effect.NoRes Nat

def keep (computation: Thunk): Thunk := computation

def positive (n: Nat): {Fail} Nat := if n == 0 then Fail.fail "zero" else n

def bound (n: Nat): {Fail} Nat :=
  let kept: Thunk := positive n
  3
