-- A variable called `at` is passed to a `rewrite` rule in brackets, where
-- `at` isn't the keyword.
import Std (Nat)

theorem atName ∀ (at n: Nat) (h: at = n): at + 0 = n := rewrite Nat.addZero (at), h
