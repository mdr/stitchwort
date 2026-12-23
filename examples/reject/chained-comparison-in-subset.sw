-- expect-error: E-COMPARISON-CHAIN
-- `⊆` doesn't chain with `∈`: write `x ∈ xs ∧ xs ⊆ ys`.

theorem found (x: Nat) (xs ys: List Nat) (h: x ∈ xs ⊆ ys): x ∈ ys := h.2 x h.1
