import Std (List)

-- A rule written twice rewrites two places. The second `List.sumCons` first
-- fits `xs.sum`, which computes to the same as `[0, ..xs].sum`; where the
-- proof then fails, the rule takes the place that fits as written,
-- `[1, ..xs].sum` (SW-7943).

theorem inTheGoal ∀ (x: Nat) (xs: List Nat) (same: xs.sum = 3): [x, ..xs].sum + 1 = [1, ..xs].sum + x :=
  rewrite List.sumCons, List.sumCons then arithmetic

theorem inAFact ∀ (x y: Nat) (xs ys: List Nat): [x, ..xs].sum + y = [y, ..ys].sum + x → xs.sum = ys.sum := given =>
  rewrite List.sumCons, List.sumCons at given then arithmetic
