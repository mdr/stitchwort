-- expect-error: E-UNSOLVED
-- `rule` is the only way, and nothing says what its `x` is.

theorem unsettled ∀ (fine: Prop) (p: Nat → Prop) (rule: ∀ (x n: Nat) => p n → fine) (k: Nat) (h: p k): fine :=
  byFacts [rule _]
