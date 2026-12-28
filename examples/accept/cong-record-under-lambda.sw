-- An `Eq.cong` whose function returns a lambda that applies its argument to
-- a record literal: `k => ((x: p) => k { proof = x })`. The literal waits for
-- its type, and until then a placeholder stands for it, applied to `k`, which
-- `Eq.cong`'s result type `b` can't mention. So `b` waits for the literal too
-- (SW-6466).
import Std (Eq, ProofBox)

type Box = { item: Nat }

theorem congProofBox ∀ (p: Prop) (a: Type) (u v: ProofBox p → a)
    (same: u = v):
    ((x: p) => u { proof = x }) = ((x: p) => v { proof = x }) :=
  Eq.cong (k => ((x: p) => k { proof = x })) same

theorem congDataBox ∀ (a: Type) (u v: Box → a)
    (same: u = v):
    ((n: Nat) => u { item = n }) = ((n: Nat) => v { item = n }) :=
  Eq.cong (k => ((n: Nat) => k { item = n })) same
