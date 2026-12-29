-- expect-error: E-TYPE-MISMATCH
-- What `passOn` is given decides what the call performs: a caller with no
-- abilities can't run one that prints.
import Std (Effect, IO, Nat)

def passOn (computation: Effect.Comp e r a): Effect.Comp e r a := computation

def early: {IO} Nat :=
  IO.print "early"
  3

def unperforming (n: Nat): Nat := passOn early
