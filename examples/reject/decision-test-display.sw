-- expect-error: E-CASES
-- A message shows a `Nat`, `Int` or `Float` decision's test as its
-- comparison, and a closed `yes` or `no` decision's test as `True` or `False`.
import Std (Float)

theorem openDecision ∀ (n: Nat): (Std.Nat.decLessEq n 2).holds = False := cases

theorem closedDecision ∀ (n: Nat): (Std.Nat.decLessEq 3 2).holds = True := cases

theorem openFloatDecision ∀ (x: Float): (Std.Float.decLessEq x 1.0).holds = False := cases

theorem closedFloatDecision: (Std.Float.decLessThan 2.0 1.0).holds = True := cases

theorem closedCharDecision ∀ (c d: Char): (c < d) = False := cases
