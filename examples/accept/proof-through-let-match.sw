-- A `match` bound by `let` computes in a `rewrite` later in the same body
-- (accept/proof-through-body-match.sw is the same in a record literal).
theorem fixedSomewhere ∀ (g: Nat → Nat) (h: ∀ (n: Nat) => g n = n): ∃ (f: Nat → Nat) => f 1 = 1 :=
  let f: Nat → Nat := match
    | Zero => Zero
    | Succ m => g (Succ m)
  Witness f (rewrite h 1)
