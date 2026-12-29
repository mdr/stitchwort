-- A `let` whose type is a computation's is given a call that performs unrun, as
-- a parameter or a result of that type is, also where the function is named
-- (SW-9157).
import Std (Effect, Nat)
import Std.Effect.Comp (Done, Call)

def Thunk: Type := Effect.Comp Effect.NoOp Effect.NoRes Nat

def IsDone (computation: Thunk): Prop := match computation with
  | Done value => Unit
  | Call () rest

def next (n: Nat): Thunk := n + 1

def keep (computation: Thunk): Thunk := computation

def bound (n: Nat): Thunk :=
  let kept: Thunk := next n
  keep kept

theorem boundIsNext ∀ (n: Nat): bound n = next n := byComputing

theorem boundDone: IsDone (bound 3) := Trivial
