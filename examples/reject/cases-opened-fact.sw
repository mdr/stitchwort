-- expect-error: E-CASES
-- An `∃` hypothesis opened: its witness is `m✝`, and each fact taken from it
-- is shown with where it came from (`held`, `held.right`).
import Std (Nat)

theorem openedFact (n: Nat) (held: ∃ (m: Nat) => m = n ∧ Nat.leq m 3 = False): n = 99 := cases
