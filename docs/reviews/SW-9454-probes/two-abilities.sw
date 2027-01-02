-- One handler for a clock and the work that moves it: refused, and the message doesn't say what to do (two handlers,
-- one inside the other, here with `State` between them).
import Std (Nat)

ability Clock where
  now: () → {Clock} Nat

ability Work where
  work: Nat → {Work} ()

def both (prog: () → {Clock, Work | e} a): {e} a :=
  let run: Nat → {e} a :=
    handle prog() with
      | return x => time => x
      | now (), resume => time => resume time time
      | work n, resume => time => resume () (time + n)
  run 0
