-- A `()` after other parameters, or in a lambda that is another's whole body,
-- is the plain lambda's `_`, as the outermost one is (thunks-in-one-form.sw):
-- two of the same are equal by computing, with a type written or without
-- (SW-9005).
import Std (Nat, Option, State)

def three (n: Nat): Nat := n

theorem inner: (x => () => three x) = (x => () => three x) := byComputing

theorem inOne: (x () => three x) = (x () => three x) := byComputing

theorem oneOrTwo: (x () => three x) = (x => () => three x) := byComputing

theorem deeper: (x y => () => three (x + y)) = (x y => () => three (x + y)) := byComputing

theorem inThunk: (x => () => () => three x) = (x => () => () => three x) := byComputing

theorem parameterTyped: ((x: Nat) => () => three x) = (x => () => three x) := byComputing

theorem oneTyped: (x => () => three x) = ((x => () => three x): Nat → () → Nat) := byComputing

theorem performing: (x => () => (State.put (x + 1); State.get ()))
      = ((x => () => (State.put (x + 1); State.get ())): Nat → () → {State Nat} Nat) :=
  byComputing

theorem inOption: Some (x => () => three x) = Some (x => () => three x) := byComputing

def later (n: Nat): Nat :=
  let add := x () => three x + n
  add 1 ()

test "run in the end" := later 5 == 6
