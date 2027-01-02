-- `arithmetic` proves that two tests of numbers are the same, and a test's
-- equation with its truth value on the left (SW-9429).
import Std (Int, Nat)

theorem falseFirst ∀ (a b c: Nat) (h: b <= a): False = (a <= c && c < b) := arithmetic

theorem trueFirst ∀ (a b: Nat) (h: a < b): True = (a <= b) := arithmetic

theorem moved ∀ (a b c d: Nat): (a + d <= c && c < b) = (a + d < c + 1 && c + 1 <= b) := arithmetic

theorem wholeNumbers ∀ (a b c: Int): (a < b && b < c) = (b < c && a + 1 <= b) := arithmetic

theorem byFact ∀ (a b c: Nat) (h: b <= c): (a < b && a < c) = (a < b) := arithmetic
