-- A `match` whose expression has a `_` that only a local definition computes is made
-- once that definition is: the body has each local definition and each `match` once,
-- also beside another `match` and beside a local definition that calls the owner
-- (SW-9279).
import Std (Bool, Nat)

type Tag (n: Nat) = | MkTag (k: Nat)

def after (n: Nat) (v: Tag (Succ n)) (k: Nat): Bool := n == k

def usedInAndOut (n k: Nat) (v: (m: Nat) → Tag m): Nat :=
  def upBy (i: Nat): Nat := Succ n
  upBy 5
    + (match after _ (v (upBy 0)) k with
      | True => upBy k
      | False => upBy 7 + 100)

def besideAnother (n k: Nat) (v: (m: Nat) → Tag m): Nat :=
  def upBy (i: Nat): Nat := Succ n
  (match k with
    | Zero => 1000
    | Succ j => j)
    + (match after _ (v (upBy 0)) k with
      | True => upBy k
      | False => upBy 7 + 100)

def besideRecursive (n k: Nat) (v: (m: Nat) → Tag m): Nat := match k with
  | Zero => 1000
  | Succ j =>
    def upBy (i: Nat): Nat := Succ n
    def go (i: Nat): Nat := besideRecursive n j v + i
    go 1
      + (match j with
        | Zero => 0
        | Succ i => besideRecursive n i v)
      + (match after _ (v (upBy 0)) k with
        | True => go k
        | False => upBy 7 + 100)

test "used in the match and out of it" := (usedInAndOut 3 3 (_ => MkTag 0), usedInAndOut 3 4 (_ => MkTag 0)) == (8, 108)

test "beside another match" := (besideAnother 3 3 (_ => MkTag 0), besideAnother 3 4 (_ => MkTag 0)) == (6, 107)

test "beside a recursive call" :=
  (besideRecursive 3 3 (_ => MkTag 0), besideRecursive 3 4 (_ => MkTag 0)) == (5529, 7844)
