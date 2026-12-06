-- Proofs lifted out of a `decreasing` definition (see
-- decreasing-lifted-proof.sw) beside a `match` on a recursive call, whose
-- motive is checked when the body is lifted: the motive mentions the
-- scrutinee's own proof, which stands for itself during that check. A
-- proof that holds a `match` of its own can't stand for itself until that
-- `match` is lifted too, and no motive needs it to.

import Std (Nat)

def less (a b: Nat) (fits: b <= a): Nat := a - b

-- A tactic argument holding a `match`, in an arm of the `match` on the
-- recursive call.
def walkDown (n: Nat): Nat
    decreasing n
:=
  match n with
    | Zero => 0
    | Succ k =>
      match walkDown k with
        | Zero => 1
        | Succ m =>
          less
            (m + 2)
            m
            (rewrite Nat.addComm m 2 then
              (match m with
                | Zero => arithmetic
                | Succ _ => arithmetic))

-- A `decreasing` proof holding a `match`, in the same place.
def stepDown (n: Nat): Nat
    decreasing n
:=
  match n with
    | Zero => 0
    | Succ k =>
      match stepDown k with
        | Zero => 1
        | Succ _ =>
          stepDown k
            [decreasing := (match k with
              | Zero => arithmetic
              | Succ _ => arithmetic)]

theorem walkDownOf3: walkDown 3 = 2 := byComputing

theorem stepDownOf3: stepDown 3 = 1 := byComputing

-- The scrutinee's own `decreasing` proof holding a `match`: it stands for
-- itself in the motive with that `match` as its draft's call.
def downTo (n: Nat): Nat
    decreasing n
:=
  match n with
    | Zero => 0
    | Succ k =>
      match downTo k
        [decreasing := (match k with
          | Zero => arithmetic
          | Succ _ => arithmetic)] with
        | Zero => 1
        | Succ m => m

theorem downToOf3: downTo 3 = 1 := byComputing
