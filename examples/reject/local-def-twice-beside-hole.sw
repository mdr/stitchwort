-- expect-error: E-DUPLICATE
-- Two local definitions of one name are still two, however often the body is
-- checked (SW-8384).
import Std (Bool, Nat)

type Tag (n: Nat) = | MkTag (k: Nat)

def after (n: Nat) (v: Tag (Succ n)) (k: Nat): Bool := n == k

def e (n k: Nat) (v: (m: Nat) → Tag m): Nat :=
  def upBy (i: Nat): Nat := Succ n
  def upBy (i: Nat): Nat := Succ (Succ n)
  match after _ (v (upBy 0)) k with
    | True => 1
    | False => 2
