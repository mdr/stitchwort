-- expect-error: E-CASES
-- A hypothesis that is a rule (`∀ n => …`): `cases` doesn't apply it, and the
-- error says so and names `byFacts`, which does.
import Std (Bool, Nat)

theorem usesRule (p: Nat → Bool) (step: ∀ (n: Nat) => (p n = True)) (k: Nat): (p k = True) ∧ k = 7 := cases
