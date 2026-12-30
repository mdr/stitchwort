-- expect-error: E-TYPE-MISMATCH
-- As match-carries-another-variable.sw, between a hypothesis and the goal
-- (SW-7837).
import Std (List, Nat)

def code (n: Nat) [auto final: 200 ≤ n]: Nat := n

def look (searched: Nat) (xs: List Nat): Nat :=
  match xs.get (searched - searched) with
    | None => code 400
    | Some blank => blank

theorem lookIsThree ∀ (xs: List Nat) (a b: Nat) (h: a - a = b - b) (k: look a xs = 3): look b xs = 3 :=
  rewrite h at k then k
