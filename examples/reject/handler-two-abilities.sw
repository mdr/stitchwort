-- expect-error: E-ABILITY
-- One `handle` with the clauses of two abilities: the message says whose they are,
-- and that two handlers, one inside the other, do it.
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
