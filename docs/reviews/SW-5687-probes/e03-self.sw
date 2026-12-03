import Std (Nat)
theorem a ∀ (n: Nat): n = n + 1 := a n
theorem c ∀ (n: Nat): n = n + 1 := match n with
  | Zero => c 0
  | Succ m => c (Succ m)
