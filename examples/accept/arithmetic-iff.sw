-- `arithmetic` proves `p ↔ q` by its two directions (SW-9435).
import Std (Nat, Int)

theorem belowIsNext ∀ (a b: Nat): a < b ↔ a + 1 <= b := arithmetic

theorem between ∀ (a b c: Nat) (h: a <= b): a <= c ∧ c <= b ↔ c <= b ∧ a <= c := arithmetic

theorem notBelow ∀ (x y: Int): ¬(x < y) ↔ y <= x := arithmetic

theorem eitherSide ∀ (a b: Nat): a ≠ b ↔ a < b ∨ b < a := arithmetic

theorem sameTwice ∀ (a b: Nat): (a < b ↔ a + 1 <= b) ∧ (b = a ↔ a = b) := arithmetic
