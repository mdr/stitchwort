-- A function that is given a computation and returns it, in whatever row that
-- is: where a plain value is wanted the call runs, as any call of a
-- computation does, if the caller may perform what it performs.
import Std (Effect, IO, Nat)

def passOn (computation: Effect.Comp e r a): Effect.Comp e r a := computation

def early: {IO} Nat :=
  IO.print "early"
  3

def unperforming (computation: Effect.Comp Effect.NoOp Effect.NoRes Nat): Nat := passOn computation

def performing: {IO} Nat := passOn early

test "one that performs nothing gives its value" := unperforming 3 = 3

def main (): {IO} () := IO.print "${performing}"
