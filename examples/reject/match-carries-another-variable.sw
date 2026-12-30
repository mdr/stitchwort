-- expect-error: E-REFL
-- After the `rewrite` both sides are the `match` inside `look`, on the same
-- list and place, and print the same. Its arm holds a proof, so it also takes
-- the variables in scope, `searched` too, and that is where they differ: the
-- note says so (SW-7837; docs/proving/behaviours.md).
import Std (List, Nat)

def code (n: Nat) [auto final: 200 ≤ n]: Nat := n

def look (searched: Nat) (xs: List Nat): Nat :=
  match xs.get (searched - searched) with
    | None => code 400
    | Some blank => blank

theorem lookSame ∀ (xs: List Nat) (a b: Nat) (h: a - a = b - b): look a xs = look b xs := rewrite h
