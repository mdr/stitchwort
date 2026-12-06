-- A `Vec` in a goal prints in brackets, its lengths hidden: `VCons x (VCons
-- y v)` is `[x, y, ..v]`, and `VNil` is `[]`.
import Std (Nat, Vec)

theorem twoMore ∀ (x y: Nat) (v: Vec Nat n): VCons x (VCons y v) = VCons y (VCons x v) := ?

theorem closed: (VCons 1 (VCons 2 VNil): Vec Nat 2) = [2, 1] := ?
