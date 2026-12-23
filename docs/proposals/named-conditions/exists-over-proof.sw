import Std (Exists)

-- Refused: `Exists` ranges over data, not over a proof.
theorem asExists ∀ (xs: List Nat) (i x: Nat) (h: ∃ (inRange: i < xs.length) => xs.getLt i = x): i < xs.length :=
  Exists.elim h (inRange same => inRange)
