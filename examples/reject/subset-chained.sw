-- expect-error: E-COMPARISON-CHAIN
-- `⊆` sits with the comparisons and doesn't chain: `a ⊆ b ⊆ c` is written
-- as two, joined with `∧`.
theorem sub (xs ys zs: List Nat): xs ⊆ ys ⊆ zs := ?
