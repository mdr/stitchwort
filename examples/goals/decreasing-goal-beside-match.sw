-- An open goal for a recursive call's `decreasing` proof, in an arm of a
-- `match` on another recursive call: the definition is checked assuming
-- the goal, as one without the `match` is. The goal's hypotheses mention
-- the scrutinee's proof, a theorem lifted out of the definition
-- (decreasing-lifted-proof.sw in examples/accept), which stands for itself
-- while the goal is stated.

import Std (Nat)

def walkDown (n: Nat): Nat
    decreasing n
:=
  match n with
    | Zero => 0
    | Succ k =>
      match walkDown k with
        | Zero => 1
        | Succ _ => walkDown k [decreasing := ?]

test "walks down to 1" := walkDown 3 == 1
