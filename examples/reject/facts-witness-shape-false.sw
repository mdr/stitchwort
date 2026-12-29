-- expect-error: E-FACTS
-- The shape says that `x` is `k`, and nothing says `p k`.

theorem wrong ∀ (p: Nat → Prop) (k other: Nat) (q: Nat → Prop) (gives: q k → p k):
    ∃ (x: Nat) => Some k = Some x ∧ p x :=
  byFacts
