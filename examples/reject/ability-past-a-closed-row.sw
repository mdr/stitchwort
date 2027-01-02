-- expect-error: E-ABILITY
-- A lambda that performs an ability its parameter's row hasn't is refused by the
-- parameter, whatever the enclosing function may perform. The message says so,
-- also where the call is a part of something else, and names the function beside
-- the one called that lets other abilities through, if there is one.
import Std (Emit, List, Nat, State)

ability Ask where
  ask: Nat → {Ask} Nat

def noisy (): {Ask, Emit Nat} () := Emit.emit (ask 1)

def whole (): {Ask} Nat :=
  let (found, _) := Emit.toList (() => noisy ())
  found.length

def part (): {Ask} Nat := (Emit.toList (() => noisy ())).fst.length

def through (): {Ask} Nat := (Emit.toListIn (() => noisy ())).fst.length

-- An operation takes a plain function. What performs can run first, but not
-- where it uses the lambda's argument.
def changed (): {Ask, State Nat} () := State.modify (+ ask 1)

def piped (): {Ask, State Nat} () := (n => n + ask 1) |> State.modify

def byItself (): {Ask, State Nat} () := State.modify (n => ask n)
