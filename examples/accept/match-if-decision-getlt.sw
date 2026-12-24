-- `f.unfold` shows `if … then xs.getLt position else …`, whose first
-- branch uses the condition's proof. A `match` on the condition, in a proof,
-- replaces the test and leaves the branch its proof. `inside` says the test
-- isn't `False`, so there is no such case.
import Std (Eq, List, Nat, Option)

def pick (xs: List Nat) (position: Nat): Nat
    decreasing position
:=
  if position < xs.length then xs.getLt position
  else if position = 0 then 0
  else pick xs (position - 1)

theorem pickInside ∀ (xs: List Nat) (position: Nat)
    (inside: position < xs.length):
    Some (pick xs position) = xs.get position :=
  rewrite pick.unfold xs position then
    match fits: position < xs.length with | True => (List.getLtGet xs position fits).flipped
