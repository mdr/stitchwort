-- expect-error: E-CASES
-- An `↔` goal is proved as its two directions; the one that fails is named and
-- its premise shown.
import Std (Nat)

theorem both (n m: Nat): n = m ↔ m = 3 := cases
