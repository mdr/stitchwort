-- expect-error: E-CASES
-- A message shows the test of a `Nat` or `Int` decision as the comparison
-- it decides, `n ≤ 2`, not as `(n.decLessEq 2).holds`.

theorem openDecision (n: Nat): (Std.Nat.decLessEq n 2).holds = False := cases

theorem closedDecision (n: Nat): (Std.Nat.decLessEq 3 2).holds = True := cases
