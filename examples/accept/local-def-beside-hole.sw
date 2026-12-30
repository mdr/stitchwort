-- A local definition that a `match`'s expression uses, beside an argument written
-- `_` that is worked out from it: the body is checked more than once, and has the
-- definition once (SW-8384).
import Std (Bool, Nat)

type Tag (n: Nat) = | MkTag (k: Nat)

def after (n: Nat) (v: Tag (Succ n)) (k: Nat): Bool := n == k

def unnamed (n k: Nat) (v: (m: Nat) → Tag m): Nat :=
  def upBy (i: Nat): Nat := Succ n
  match after _ (v (upBy 0)) k with
    | True => 1
    | False => 2

def named (n k: Nat) (v: (m: Nat) → Tag m): Nat :=
  def upBy (i: Nat): Nat := Succ n
  match h: after _ (v (upBy 0)) k with
    | True => 1
    | False => 2

theorem either ∀ (n k: Nat) (v: (m: Nat) → Tag m): (n == k) = True ∨ (n == k) = False :=
  def upBy (i: Nat): Nat := Succ n
  match h: after _ (v (upBy 0)) k with
    | True => Inl h
    | False => Inr h

test "matched" := (unnamed 3 3 (_ => MkTag 0), named 3 4 (_ => MkTag 0)) == (1, 2)
