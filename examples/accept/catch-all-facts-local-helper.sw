-- A body checked again for what a catch-all arm knows makes its local
-- helper `go` anew: the first try's is forgotten, not kept beside it
-- (SW-7900).
import Std (auto, Nat, Unit)

def oneArm (c: Unit) (n: Nat): Nat :=
  def go (k: Nat): Nat := match k with
    | 0 => 0
    | Succ j => go j
  match n with
    | 3 => go n
    | _ =>
      (let p: n ≠ 3 := (match c with
         | Trivial => auto);
       go 1)

test "the catch-all arm" := oneArm Trivial 5 == 0
