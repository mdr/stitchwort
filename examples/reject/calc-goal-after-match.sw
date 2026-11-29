-- expect-error: E-CALC-GOAL
-- The `match` on `x == y` has replaced the test in the goal by `False`, but
-- the calc's first line is written in the arm, so it still has the test: the
-- error says the `match` refined the goal and shows the goal's current form.
theorem countAfterMatch ∀ (x y: Nat) (rest: List (Nat, Nat)) (m: Nat)
    (hold: rest.count (pair => pair.fst != pair.snd) = m)
    (step: [(x, y), ..rest].count (pair => pair.fst != pair.snd) = 1 + m):
    [(x, y), ..rest].count (pair => pair.fst != pair.snd) = 1 + m :=
  match h: x == y with
    | True => byComputing
    | False =>
      calc [(x, y), ..rest].count (pair => pair.fst != pair.snd)
        _ = 1 + m := step
