theorem countNewNatLe ∀ (xs: List Nat) (seen: Set Nat): countNew xs seen ≤ xs.length := match (countNewing xs seen) with
  | 0 => arithmetic
  | _ => arithmetic

theorem countNewNatLe2 ∀ (xs: List Nat) (seen: Set Nat): countNew xs seen ≤ xs.length :=
  match induct (countNewing xs seen) with
    | eq1 _ => arithmetic
    | eq2IfTrue _ _ _ _ _ => arithmetic
