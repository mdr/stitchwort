-- `byFacts` gives an unknown the value that the shape of a premise fixes:
-- `Some k = Some x` holds for `k` alone, whatever `x` is for (SW-8513).

theorem alone ∀ (fine: Prop) (k: Nat) (rule: ∀ (x: Nat) => Some k = Some x → fine): fine := byFacts

theorem flipped ∀ (fine: Prop) (k: Nat) (rule: ∀ (x: Nat) => Some x = Some k → fine): fine := byFacts

-- The other premise is proved of the value: no fact is `p x` for some `x`.
theorem thenProved ∀ (p: Nat → Prop) (known fine: Prop) (k: Nat) (rule: ∀ (x: Nat) => Some k = Some x → p x → fine)
    (gives: known → p k) (have: known):
    fine :=
  byFacts

-- The first premise says too little of `x` to fix it, the second fixes it.
theorem later ∀ (p: Nat → Prop) (known fine: Prop) (k: Nat) (rule: ∀ (x: Nat) => p (x + x) → Some k = Some x → fine)
    (gives: known → p (k + k)) (have: known):
    fine :=
  byFacts

-- Two fields, one of them inside another constructor.
theorem fields ∀ (fine: Prop) (j k: Nat) (rule: ∀ (x y: Nat) => (Some j, k) = (Some x, y) → fine): fine := byFacts

theorem successor ∀ (fine: Prop) (k: Nat) (rule: ∀ (x: Nat) => k + 1 = x + 1 → fine): fine := byFacts

-- A fact that is the premise comes first: `p` is known of the value it gives.
theorem factFirst ∀ (p: Nat → Prop) (known fine: Prop) (j k: Nat) (rule: ∀ (x: Nat) => Some k = Some x → p x → fine)
    (same: Some k = Some j)
    (gives: known → p j) (have: known):
    fine :=
  byFacts
