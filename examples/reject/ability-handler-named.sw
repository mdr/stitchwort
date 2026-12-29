-- expect-error: E-ABILITY
-- The note names the library's function that handles the ability, found by its
-- type. None for the program's own ability, nor for `Clock`, which has a real
-- handler and others for tests.
import Std (Clock, Duration, State)

ability Ask where
  ask: () → {Ask} Nat

def shout (n: Nat): Nat :=
  IO.print "hi"
  n

def current (n: Nat): Nat := n + State.get()

def asked (n: Nat): Nat := n + Ask.ask()

def pausing (length: Duration): () := Clock.pause length
