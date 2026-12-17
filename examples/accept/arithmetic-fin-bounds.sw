-- `arithmetic` bounds a `Fin.toNat` atom by its index (`Fin.toNatLt`) and
-- reads `(Fin.ofNatLt n i h).toNat` as `i` (`Fin.toNatOfNatLt`).

import Std (Fin)

theorem t ∀ (k: Nat) (i: Fin k): i.toNat < k + 1 := arithmetic

theorem u ∀ (n: Nat) (h: n < 5): (Fin.ofNatLt 5 n h).toNat < 7 := arithmetic
