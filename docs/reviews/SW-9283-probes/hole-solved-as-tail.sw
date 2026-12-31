-- `_` is taken to be `rest`, and the proof is refused; it is right with the list written out.
import Std (List, Nat)

def weigh (xs: List Nat): Nat := (xs.filter (> 3)).sumBy (+ 1)

theorem refused ∀ (x: Nat) (rest: List Nat): weigh [x, ..rest] = [x, ..rest].sumBy (n => if n > 3 then n + 1 else 0) :=
  List.sumByFilter _ (+ 1) (> 3)

theorem accepted ∀ (x: Nat) (rest: List Nat): weigh [x, ..rest] = [x, ..rest].sumBy (n => if n > 3 then n + 1 else 0) :=
  List.sumByFilter [x, ..rest] (+ 1) (> 3)
