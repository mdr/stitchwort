-- expect-error: E-FACTS
-- `f k = f x` may hold for other `x` than `k`: nothing is guessed.

theorem inCall ∀ (f: Nat → Nat) (k: Nat): ∃ (x: Nat) => f k = f x := byFacts
