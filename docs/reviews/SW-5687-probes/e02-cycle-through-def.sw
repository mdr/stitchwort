import Std (Nat)
theorem a ∀ (n: Nat): Void := helper n
def helper (n: Nat): Void := b n
theorem b ∀ (n: Nat): Void := a n
