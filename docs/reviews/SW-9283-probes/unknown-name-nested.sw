-- One unknown name: 0.1 s, 0.4 s, 2.5 s and 13 s to refuse, 5 to 6 times more a level.
import Std (List, Nat)

theorem use ∀ (n: Nat) (p: n = n): n = n := p

theorem none ∀ (n: Nat): n = n := (List.nosuch _).left
theorem one ∀ (n: Nat): n = n := use _ (List.nosuch _).left
theorem two ∀ (n: Nat): n = n := use _ (use _ (List.nosuch _).left)
theorem three ∀ (n: Nat): n = n := use _ (use _ (use _ (List.nosuch _).left))
