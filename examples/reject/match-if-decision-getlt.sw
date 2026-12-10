-- expect-error: E-MATCH-MOTIVE

-- `f.unfold` shows `if inside: … then xs.getLt position else …`, whose first
-- branch's proof depends on the decision, so a `match` on the condition
-- can't generalise it. The error's note points to `match induct (pick xs
-- position)`, which splits along the function's own cases instead.
import Std (Eq, List, Nat, Option)

def pick (xs: List Nat) (position: Nat): Nat
    decreasing position
:=
  if inside: position < xs.length then xs.getLt position
  else if position = 0 then 0
  else pick xs (position - 1)

theorem pickInside ∀ (xs: List Nat) (position: Nat)
    (inside: position < xs.length):
    Some (pick xs position) = xs.get position :=
  rewrite pick.unfold xs position then
    match fits: position < xs.length with
      | True => byComputing
      | False => byComputing
