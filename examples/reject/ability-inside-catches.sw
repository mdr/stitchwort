-- expect-error: E-ABILITY
-- An ability performed inside `Fail.toResult` is refused where the outermost
-- call that lets it through is run. The error is at what performs it, however
-- many calls that is inside, and not at what performs one handled there.
import Std (Fail, IO, Nat, Result, State, Text)

ability Ask where
  ask: () → {Ask} Nat

def caught (r: Result Nat Text): Nat := match r with
  | Ok n => n
  | Err e => e.length

def inOne (x: Nat): Nat :=
  caught
    (Fail.toResult (() =>
      Fail.ensure (x > 3) "small"
      IO.print "a"
      x))

def innermost (x: Nat): {State Nat} Nat :=
  caught
    (Fail.toResult (() =>
      let b :=
        caught
          (Fail.toResult (() =>
            State.modify (s => s + x)
            IO.print "b"
            x))
      b + 1))

def outermost (x: Nat): {State Nat} Nat :=
  caught
    (Fail.toResult (() =>
      let b := caught (Fail.toResult (() => State.get () + x))
      IO.print "c"
      b + 1))

def handledBefore (x: Nat): Nat :=
  caught
    (Fail.toResult (() =>
      let a := State.eval 0 (() =>
        State.modify (s => s + x)
        State.get ())
      let b :=
        handle ask() + a with
          | return y => y
          | ask _, k => k 3
      State.modify (s => s + b)
      b))

def inMessage (x: Nat): Nat :=
  caught
    (Fail.toResult (() =>
      Fail.ensure (x > 2) "not ${ask()}"
      x))
