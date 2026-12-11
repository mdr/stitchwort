-- `calc` chains of `↔` steps: each step `_ ↔ q := proof` proves the line
-- before it is equivalent to `q`, and the chain is joined with `Iff.trans`.
theorem three ∀ (p q r s: Prop) (pq: p ↔ q) (qr: q ↔ r) (rs: r ↔ s): p ↔ s := calc p
  _ ↔ q := pq
  _ ↔ r := qr
  _ ↔ s := rs

-- The ASCII spelling is `<->`.
theorem ascii ∀ (p q r: Prop) (pq: p <-> q) (qr: q <-> r): p <-> r := calc p
  _ <-> q := pq
  _ <-> r := qr

-- An `=` step between propositions goes with `↔` steps, as it goes with
-- orders: the chain proves `↔`.
theorem withEq ∀ (p q r: Prop) (pq: p = q) (qr: q ↔ r): p ↔ r := calc p
  _ = q := pq
  _ ↔ r := qr

-- A step with no proof holds when its two sides compute to the same
-- proposition (`Iff.refl`). A proposition with a comparison in it is
-- bracketed, as any `calc` expression is: the relation outside the brackets
-- is the step's.
theorem computed ∀ (n: Nat) (h: n = 3 ↔ 3 = n): n + 0 = 3 ↔ 3 = n := calc (n + 0 = 3)
  _ ↔ (n = 3)
  _ ↔ (3 = n) := h

-- With no goal, the chain proves what its steps add up to.
theorem noGoal ∀ (p q r: Prop) (pq: p ↔ q) (qr: q ↔ r) (x: p): r :=
  let chain := calc p
    _ ↔ q := pq
    _ ↔ r := qr
  chain.forward x
