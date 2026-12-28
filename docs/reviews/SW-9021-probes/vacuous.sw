namespace Probe

import Std (Nat, List)

-- Hypotheses that can't both hold.
theorem between ∀ (n: Nat) (low: n > 10) (high: n < 5): n * n = 7 := arithmetic

-- A hypothesis nobody can supply, hidden in a definition.
def Ready (xs: List Nat): Prop := xs.length < 0

theorem readySorted ∀ (xs: List Nat) (ready: Ready xs): xs = [] := arithmetic

-- Conclusion repeats a hypothesis.
theorem safeIfSafe ∀ (xs: List Nat) (safe: xs.length < 10): xs.length < 10 := safe

-- `∃` met by a trivial witness: reads "there is a divisor", says "1 divides n".
theorem hasDivisor ∀ (n: Nat): ∃ (d: Nat) => n % d = 0 := Witness 1 (Nat.modOne n)

-- `∨` met by the easy side every time.
theorem smallOrAny ∀ (n: Nat): n < 10 ∨ n ≥ 0 := Inr arithmetic
