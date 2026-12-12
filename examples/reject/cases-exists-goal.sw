-- expect-error: E-CASES
-- An `∃` goal: `cases` doesn't choose the witness, and the error says to give it.
import Std (Nat)

theorem hasFive (n: Nat) (h: n = 5): ∃ (m: Nat) => m = 6 := cases
