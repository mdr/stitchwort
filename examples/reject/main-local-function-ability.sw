-- expect-error: E-ABILITY
-- The type to add `Clock` to is `stamp`'s, not `main`'s, so the message
-- still offers that.
import Std (Clock)

def main(): {IO} () :=
  let stamp: () → {IO} () := () => IO.print "${(Clock.now ()).toMicros}"
  Clock.real (() => stamp ())
