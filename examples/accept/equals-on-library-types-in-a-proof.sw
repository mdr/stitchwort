-- `==` on a library type unfolds no further than what still names the type, so
-- a proof about `i == Mod.neg Mod.one` finds which `n` is meant though the goal
-- is the only thing that says it. The same for a value left as `_`.
import Std (Array, Bool, Byte, DecEq, Fin, Mod, Nat, SafeNat, Vec)

theorem modulus ∀ [n: Nat] (b: Bool) (i: Mod n) (h: i = Mod.neg Mod.one): (b || i == Mod.neg Mod.one) = True :=
  Bool.orRight (rewrite h then DecEq.refl (Mod.neg Mod.one))

theorem array ∀ (b: Bool) (i: Array Nat) (h: i = Array.empty): (b || i == Array.empty) = True :=
  Bool.orRight (rewrite h then DecEq.refl Array.empty)

theorem fin ∀ [n: Nat] (b: Bool) (i: Fin (Succ n)) (h: i = Fin.FZero): (b || i == Fin.FZero) = True :=
  Bool.orRight (rewrite h then DecEq.refl Fin.FZero)

theorem vec ∀ (b: Bool) (i: Vec Nat 0) (h: i = Vec.VNil): (b || i == Vec.VNil) = True :=
  Bool.orRight (rewrite h then DecEq.refl Vec.VNil)

theorem byte ∀ (b: Bool) (i j: Byte) (h: i = j): (b || i == j) = True := Bool.orRight (rewrite h then DecEq.refl _)

theorem safeNat ∀ (b: Bool) (i: SafeNat) (h: i = SafeNat.capped 3): (b || i == SafeNat.capped 3) = True :=
  Bool.orRight (rewrite h then DecEq.refl _)
