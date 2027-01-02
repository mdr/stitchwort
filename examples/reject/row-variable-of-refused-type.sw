-- expect-error: E-POSITIVITY
-- `Thread` is refused, and that is the only error: `e` in the type of `thread`,
-- a variable that `Thread e` would bind, isn't called an unknown name.
import Std.Effect (Effects)

ability Turns where
  pass: () → {Turns} ()

type Thread (e: Effects) = | Ended | Waits (go: () → {e} Thread e)

def thread (prog: () → {Turns | e} ()): {e} Thread e :=
  handle prog() with
    | return _ => Ended
    | pass (), resume => Waits (() => resume ())
