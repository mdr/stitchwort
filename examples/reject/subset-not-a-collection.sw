-- expect-error: E-TYPE-MISMATCH
-- Each side of `⊆` is something `∈` accepts: a list, a set, a map, a bag or a bimap.
theorem sub ∀ (n: Nat) (xs: List Nat): n ⊆ xs := ?
