-- `match induct` where the goal isn't a statement as written (here an
-- argument's type): each case's goal still shows the call with the case's
-- targets, `countAbove k [] ≤ [].length`, not the case's own type, which has
-- the equation's right side in the call's place (`0 ≤ [].length`).
import Std (Bool, Eq, List, Nat)

def countAbove (k: Nat): List Nat → Nat
  | [] => 0
  | [x, ..xs] => if Nat.leq k x then Succ (countAbove k xs) else countAbove k xs

def keep (p: Prop) (h: p): p := h

theorem le ∀ (k: Nat) (xs: List Nat): countAbove k xs ≤ xs.length :=
  keep (countAbove k xs ≤ xs.length) (match induct (countAbove k xs) with ?)
