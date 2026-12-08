-- `match induct` on a function with an instance argument whose type no
-- argument before the motive fixes: `{v}`, and so `[ordV: Ord v]`, come from
-- the call's own arguments (SW-6249).
import Std (List, Nat, Ord, Set)

def countNew [auto ordV: Ord v]: List v → Set v → Nat
  | [], _ => 0
  | [x, ..rest], seen => if x ∈ seen then countNew rest Set.empty else Succ (countNew rest (seen.insert x))

theorem countNewLe ∀ [auto ordV: Ord v] (xs: List v) (seen: Set v): countNew xs seen ≤ xs.length :=
  match induct (countNew xs seen) with
    | eq1 _ => arithmetic
    | eq2IfTrue _ _ _ _ _ => arithmetic
    | eq2IfFalse _ _ _ _ _ => arithmetic

-- At a type with a global instance.
theorem countNewNatLe ∀ (xs: List Nat) (seen: Set Nat): countNew xs seen ≤ xs.length :=
  match induct (countNew xs seen) with
    | eq1 _ => arithmetic
    | eq2IfTrue _ _ _ _ _ => arithmetic
    | eq2IfFalse _ _ _ _ _ => arithmetic
