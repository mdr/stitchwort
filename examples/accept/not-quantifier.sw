-- `¬` takes a quantifier as its operand, which extends as far right as it
-- can, as in Lean: `¬∀ x => P x ∧ Q x` is `¬(∀ x => P x ∧ Q x)`, and
-- `a ∧ ¬∃ x => P x` is `a ∧ ¬(∃ x => P x)` (SW-6252). To end the quantifier
-- sooner, bracket it with its `¬`: `(¬∀ x => P x) ∧ Q`.

import Std (Exists)

theorem oneIsNotZero: 1 = 0 → Void
  | ()

theorem notAllZero: ¬∀ (n: Nat) => n = 0 := all => oneIsNotZero (all 1)

theorem notAllZeroAndSmall: ¬∀ (n: Nat) => n = 0 ∧ n < 5 := all => oneIsNotZero (all 1).left

theorem noneBelowZero: ¬∃ (n: Nat) => n + 1 = 0 := some => Exists.elim some (n same => match same with | ())

theorem stillTrueAndNotAll: 1 = 1 ∧ ¬∀ (n: Nat) => n = 0 := Both byComputing notAllZero

theorem bracketedNotAll: (¬∀ (n: Nat) => n = 0) ∧ 1 = 1 := Both notAllZero byComputing

theorem notNotAll: ¬¬∀ (n: Nat) => n = n := never => never (n => byComputing)
