-- expect-error: E-FACTS
-- `f k = f x` may hold for other values than `k`, so `byFacts` doesn't take
-- `x` to be `k`, though that would do (SW-8513).
theorem call ∀ (f: Nat → Nat) (fine: Prop) (k: Nat) (rule: ∀ (x: Nat) => f k = f x → fine): fine := byFacts
