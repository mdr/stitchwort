-- `arithmetic` in an arm of an unnamed `match` whose scrutinee is in the
-- goal: the `0` arm's goal `f n = 0` fails as it stands, and holds with
-- the `match`'s equation in scope, so `arithmetic` notes that it wanted
-- the equation, as `byDecision` and `byComputing` do, and the arms are
-- checked again with it. match-equation-wanted-note.sw has the same for
-- `byComputing`.
import Std (Void)

theorem atZero ∀ (f: Nat → Nat) (h: ∀ (k: Nat) => f k ≠ 0) (n: Nat): 1 <= f n := match f n with
  | 0 => Void.impossible (h n arithmetic)
  | Succ v => arithmetic
