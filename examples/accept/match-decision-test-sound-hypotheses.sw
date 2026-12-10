-- A `match` on a decision's test `d.holds` while the goal applies `d.sound`
-- to hypotheses about that test (SW-2708): generalising `d.holds` retypes
-- `x` and `y` as `X = True`, so `d.sound x` is carried along the `match`'s
-- equation `e: d.holds = X`, as it is in an `if` on the decision. The
-- `False` case can't happen: `x` says the test is `True`.
theorem sameSound ∀ [p: Prop] (d: Decidable p) (x y: d.holds = True): d.sound x = d.sound y := match e: d.holds with
  | True => byComputing

-- `d.complete h`, whose type `d.holds = True` mentions the test, is carried
-- the other way, in both cases.
theorem sameComplete ∀ [p: Prop] (d: Decidable p) (h k: p): d.complete h = d.complete k := match e: d.holds with
  | True => byComputing
  | False => byComputing
