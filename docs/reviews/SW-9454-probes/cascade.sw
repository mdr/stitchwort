-- The second error is not one: `e` is fine, and goes away when `Thread` is right.
import Std.Effect (Effects)
import Std (Nat)

ability Turns where
  pass: () → {Turns} ()

type Thread (e: Effects) = | Ended | Waits (go: () → {e} Thread e)

def thread (prog: () → {Turns | e} ()): {e} Thread e :=
  handle prog() with
    | return _ => Ended
    | pass (), resume => Waits (() => resume ())
