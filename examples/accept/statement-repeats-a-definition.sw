-- A statement that repeats a definition's body, with a handler inside others
-- around a program that isn't known, is equal to a call of it by computing: both
-- are read the same way.
import Std (Fail, Nat, Result, State, Throw)

def whole (prog: () → {Throw Nat, Fail, State Nat} Nat): Result (Pair Nat (Result Nat Nat)) Text :=
  Fail.toResult (() => State.run 0 (() => Throw.toResult prog))

theorem written ∀ (prog: () → {Throw Nat, Fail, State Nat} Nat):
    whole prog = Fail.toResult (() => State.run 0 (() => Throw.toResult prog)) :=
  byComputing
