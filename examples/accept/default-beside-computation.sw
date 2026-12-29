-- A parameter with a default is filled only by name, so an argument, or what is
-- piped in, goes to the next one: that one's type says whether the argument is
-- run first (SW-8483).
import Std (Effect, Fail, Nat)

def Thunk: Type := Effect.Comp Effect.NoOp Effect.NoRes Nat

def next (n: Nat): Thunk := n + 1
def positive (n: Nat): {Fail} Nat := if n == 0 then Fail.fail "zero" else n

def number (first: Thunk := next 1) (n: Nat): Nat := n * 2
def unrun (n: Nat := 1) (computation: Thunk): Nat := n

def ran (n: Nat): {Fail} Nat := number (positive n)
def ranPiped (n: Nat): {Fail} Nat := positive n |> number
def passedPiped (n: Nat): Nat := next n |> unrun

test "run" := Fail.orElse [] (() => [ran 4, ranPiped 5]) == [8, 10]
test "run and failed" := Fail.orElse 7 (() => ran 0) == 7
test "passed" := passedPiped 3 == 1
