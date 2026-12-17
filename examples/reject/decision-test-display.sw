-- expect-error: E-CASES
-- A message shows the test of a `Nat`, `Int` or `Float` decision as the
-- comparison it decides, `n ≤ 2`, not as `(n.decLessEq 2).holds`.
import Std (Float)

theorem openDecision ∀ (n: Nat): (Std.Nat.decLessEq n 2).holds = False := cases

theorem closedDecision ∀ (n: Nat): (Std.Nat.decLessEq 3 2).holds = True := cases

theorem openFloatDecision ∀ (x: Float): (Std.Float.decLessEq x 1.0).holds = False := cases

theorem closedFloatDecision: (Std.Float.decLessThan 2.0 1.0).holds = True := cases
