-- A goal about a function written with `let x <- e` shows the `flatMap` and
-- `map` it stands for (D3823): here, the hypothesis after splitting on the
-- first lookup is the rest of the block, a `map` over the second.
import Std (Option)

def both (m: List (Nat, Nat)) (a b: Nat): Option Nat :=
  let x <- m.lookup a
  let y <- m.lookup b
  Some (x + y)

theorem bothFindsFirst ∀ (m: List (Nat, Nat)) (a b v: Nat) (h: both m a b = Some v): m.lookup a ≠ None :=
  Option.flatMapEqSome (m.lookup a) (x => (m.lookup b).map (y => x + y)) v h (u found rest => ?)
