-- Where a computation is itself what is wanted (a parameter, a result, a `let` or a list of a computation type), a call whose function is worked out by an expression is passed on unrun, as a call by name is.
import Std (Effect, IO, List, Nat)
import Std.Effect.Comp (Done, Call)

def Thunk: Type := Effect.Comp Effect.NoOp Effect.NoRes Nat

def IsDone (computation: Thunk): Prop := match computation with
  | Done value => Unit
  | Call () rest

def one (n: Nat): Thunk := n

def two (n: Nat): Thunk := n + 1

def keep (computation: Thunk): Thunk := computation

def returned (c: Nat): Thunk := (if c == 0 then one else two) 3

def passed (c: Nat): Thunk := keep ((if c == 0 then one else two) 3)

def branches (c: Nat): Thunk := if c == 0 then (if c == 0 then one else two) 3 else one 4

def bound (c: Nat): Thunk :=
  let kept: Thunk := (if c == 0 then one else two) 3
  keep kept

theorem unrun: returned 0 = Done 3 := byComputing

theorem passedDone: IsDone ((if 0 == 0 then one else two) 3) := Trivial

theorem boundDone: IsDone (bound 0) := Trivial

def inIO (c: Nat): {IO} Nat :=
  let kept: Thunk := (if c == 0 then one else two) 3
  let many: List Thunk := [(if c == 0 then one else two) 3, one 4]
  let done: IsDone (one 3) := Trivial
  many.length

def main(): {IO} () := IO.print "${inIO 0}"
