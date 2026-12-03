namespace Prog
import Std (List, Nat, Cost)
import Std.Cost (O)

--| Quadratic: walks the rest of the list once per element.
def slow: (xs: List Nat) → Nat
  | [] => 0
  | [x, ..rest] => rest.length + slow rest

theorem slowTimeSmall ∀ (xs: List Nat): slow.time xs ≤ 1 := ?

theorem slowConstant: slow.time ∈ O (1) := Cost.ofLe _ _ 1 0 (xs => slowTimeSmall xs)
