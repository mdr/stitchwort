-- A parameter with a default is filled only by name, so an argument, or what is
-- piped in, goes to the next one: that one's type says whether the argument is
-- run first (SW-8483). One that is a computation is passed as it is, as it is
-- where it is piped in (SW-9166).
import Std (Effect, Fail, List, Nat)

def Thunk: Type := Effect.Comp Effect.NoOp Effect.NoRes Nat

def next (n: Nat): Thunk := n + 1
def positive (n: Nat): {Fail} Nat := if n == 0 then Fail.fail "zero" else n

def number (first: Thunk := next 1) (n: Nat): Nat := n * 2
def unrun (n: Nat := 1) (computation: Thunk): Nat := n

def ran (n: Nat): {Fail} Nat := number (positive n)
def ranPiped (n: Nat): {Fail} Nat := positive n |> number
def passedPiped (n: Nat): Nat := next n |> unrun
def passed (n: Nat): Nat := unrun (next n)
def passedNamed (n: Nat): Nat := unrun (n := 2) (next n)

def atHead: List Nat → Thunk
  | [] => 0
  | [x, ..xs] => x

def held (n: Nat := 1) (computation: Thunk): List Thunk := [computation]

def passedHeld (xs: List Nat): List Thunk := held (atHead xs)
def pipedHeld (xs: List Nat): List Thunk := atHead xs |> held

-- Run and wrapped again, it would be `Done …`, which `atHead xs` isn't known to
-- be.
theorem heldAsPiped ∀ (xs: List Nat): passedHeld xs = pipedHeld xs := byComputing

test "run" := Fail.orElse [] (() => [ran 4, ranPiped 5]) == [8, 10]
test "run and failed" := Fail.orElse 7 (() => ran 0) == 7
test "passed" := [passed 3, passedPiped 3, passedNamed 3] == [1, 1, 2]
