-- In a case of `match induct`, a hypothesis says `name ∈ open`, as it was
-- written, and a part of it can be read (SW-9444).
import Std (List, Map, Nat, Set, Text)

def count (open: Set Text) (todo: List Text): Nat := match todo with
  | [] => 0
  | [name, ..rest] => if name ∈ open then count (open.remove name) rest else 1

theorem someOnPath ∀ (m: Map Text Nat) (open: Set Text) (todo path: List Text)
    (apart: ∀ (name ∈ m) => name ∈ open ∨ name ∈ path)
    (all: ∀ (name ∈ todo) => name ∈ m):
    count open todo = 1 → path ≠ [] :=
  match induct (count open todo) with
    | eq1 open => one => (match one with | ())
    | eq2IfTrue open name rest free ih => ?
    | eq2IfFalse open name rest shut => one none =>
      match apart name (all name (Inl byComputing)) with
        | Inl free => shut.read free.read
        | Inr on => (rewrite none at on then on).impossible

theorem goalToo ∀ (open: Set Text) (todo: List Text) (k: Text): k ∈ open → count open todo = 0 → todo = [] :=
  match induct (count open todo) with
    | eq1 open => held none => byComputing
    | eq2IfTrue open name rest free ih => ?
    | eq2IfFalse open name rest shut => held none => (match none with | ())
