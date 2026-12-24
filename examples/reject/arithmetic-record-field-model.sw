-- expect-error: E-ARITHMETIC
-- A false statement about records with a proof field: the model shown is of
-- weights the type allows (each at most 30,000 grams), not of any numbers.
import Std (Nat)

type Weight = { grams: Nat, ok: 0 < grams ∧ grams ≤ 30000 }

theorem tooStrong ∀ (a b: Weight): a.grams + b.grams < 60000 := arithmetic
