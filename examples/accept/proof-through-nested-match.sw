-- A `match` inside another `match`'s arm, in a body, computes in a
-- `rewrite` later in the same body: both are defined before the body is
-- checked again, the inner one first.
theorem secondFixed ∀ (g: Nat → Nat) (h: ∀ (n: Nat) => g n = n): ∃ (f: Nat → Nat → Nat) => f 1 2 = 2 :=
  let f: Nat → Nat → Nat := match
    | Zero => n => n
    | Succ _ =>
      match
        | Zero => Zero
        | Succ m => g (Succ m)
  Witness f (rewrite h 2)
