-- An `Eq.cong` whose function returns a lambda that applies its argument to
-- a record literal: `k => ((x: p) => k { proof = x })`. The function is
-- checked before its type is known, so the literal waits for its type, and
-- the waiting literal is applied to `k`, outside the scope of `Eq.cong`'s
-- `b`. The result type `(x: p) → …` can't be `b` while it mentions the
-- literal, so the comparison waits for the literal to be filled; it used to
-- fail with "expected `_b`" until `b` was given (SW-6466, from the
-- knot-streams probe's `funextBoxed`).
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
